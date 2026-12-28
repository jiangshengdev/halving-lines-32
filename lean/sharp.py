#!/usr/bin/env python3
"""Recompile all sources in a selected proof and replay its full kernel closure.

Only the explicitly named modules are built. SHARP_JOBS sets the number
of independent Lean processes; each module itself is built synchronously.
"""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys
import time

sys.dont_write_bytecode = True
os.chdir(Path(__file__).resolve().parent)
os.environ.setdefault("LEAN_NUM_THREADS", "2")
jobs = int(os.environ.get("SHARP_JOBS","1"))
if jobs < 1:
    raise ValueError("SHARP_JOBS must be positive")
started = time.monotonic()

def run(*args):
    subprocess.run(args,check=True)

def shared_lib(src,dest):
    run("leanc","-O3","-DLEAN_EXPORTING","-fPIC","-shared",src,"-o",dest)

checkpoint = sys.argv[1] if len(sys.argv)>1 else "entry"
module,*roots = Path("Sharp",checkpoint+".roots").read_text().split()
assert roots
out = Path(".lake/build/lib/lean")
deps = {}
paths = {}
base = {"H30"}

def scan(name):
    if name in paths:
        return
    path = Path(*name.split(".")).with_suffix(".lean")
    paths[name] = path
    imports = re.findall(r"^(?:public )?(?:meta )?import\s+([\w.]+)",path.read_text(),re.M)
    deps[name] = {i for i in imports if i.startswith("Sharp.")}
    if "H30.Lower70" in imports:
        base.add("H30.Lower70")
    for i in sorted(deps[name]):
        scan(i)

scan(module)
print("CHECKPOINT",checkpoint,len(paths),"Sharp modules",jobs,"workers",flush=True)
run("lean","--version")
run("lake","build",*sorted(base))
os.environ["LEAN_PATH"] = subprocess.check_output(
    ["lake","env","printenv","LEAN_PATH"],text=True).strip()
(out/"Sharp").mkdir(exist_ok=True,parents=True)
names = {p.stem for p in paths.values()}
old = {n for n in names if re.fullmatch("[WB][0-9]+_[0-9]+_[0-9]+",n)}
boxes = names & {"BoxK8","BoxK9","BoxK10"}
small = {n for n in names if n.startswith("LocalSmallBan")}
wide = [s for s in ["left","mid"] if "W11"+s.capitalize()+"Pages" in names]
tables = {n for n in names if re.fullmatch("T1[12]([a-f]|Center)",n)}
fresh = {d for d in ["box","w11","price","side"] if not Path(".lake",d).exists()}
if old or boxes or small or wide:
    run("lean","-c",".lake/reader.c","H28/Finite/DataLoader.lean")
    shared_lib(".lake/reader.c",".lake/reader.so")
if old:
    from Sharp.Gen import weights
    weights.prepare()
    proposals = {("B" if e else "W")+f"{k}_{a}_{b}":(k,a,b,w,e)
                 for k,a,b,w,e in weights.weights()}
if small:
    run(sys.executable,"-B","Sharp/Gen/localSmall.py","--data-only")
if wide:
    run(sys.executable,"-B","Sharp/Gen/w11.py","--data-only",*wide)
if tables:
    from Sharp.Gen import side
    side.prepare()

def report(*fields):
    # Keep each record together when multiple compilers write to one log.
    sys.stdout.write(" ".join(map(str,fields))+"\n")
    sys.stdout.flush()

def inputs(path):
    """Digest every loaded literal in its source order, with its byte length."""
    digest = hashlib.sha256()
    # The reader's own elab declaration contains the token followed by a
    # closing quote. Only literal paths on the same line are inputs.
    blobs = re.findall(r'(?:readLE|priceLE)% "([^"\n]+)"',path.read_text())
    total = 0
    for blob in blobs:
        data = (path.parent/blob).read_bytes()
        total += len(data)
        digest.update(len(data).to_bytes(8,"little"))
        digest.update(data)
    if blobs:
        report("INPUT",path.stem,len(blobs),total,digest.hexdigest())

# Each generated page has exactly one consumer. In a fresh verifier
# workspace reclaim these transient pages only after successful compilation.
# Never remove inputs in a previously populated development workspace.
def build(name):
    path = paths[name]
    tag = path.stem
    target = out / path.with_suffix(".olean")
    time0 = time.monotonic()
    report("SOURCE",hashlib.sha256(path.read_bytes()).hexdigest(),path)
    if tag in old:
        weights.generate(*proposals[tag],source=False)
    if tag in boxes:
        run(sys.executable,"-B","Sharp/Gen/box.py","--data-only",tag)
    flags = []
    if tag in old|boxes|small or tag in {"W11LeftPages","W11MidPages"}:
        flags.append("--load-dynlib=.lake/reader.so")
    if tag=="Read":
        flags.extend(["-c",".lake/sharpread.c"])
    if tag in tables:
        # The shared generator emits the center and its four dependent wings
        # together. The latter import Sharp.T12Center and cannot race it.
        if tag not in side.SHARED or tag=="T12Center":
            side.propose(tag)
        flags.append("--load-dynlib=.lake/sharpread.so")
    inputs(path)
    run("lean","-j1","-DElab.async=false","-DautoImplicit=false","-DwarningAsError=true",
        "-s65536",*flags,"-o",target,path)
    if tag=="Read":
        shared_lib(".lake/sharpread.c",".lake/sharpread.so")
    if tag in old | boxes | small | tables or tag in {"W11LeftPages","W11MidPages"}:
        if tag in old:
            d, child = "price", tag
        elif tag in boxes | small:
            d, child = "box", tag
        elif tag in tables:
            d, child = "side", tag
        else:
            d, child = "w11", tag[3:-5].lower()
        if d in fresh:
            for page in Path(".lake",d,child).glob("*.dat" if d=="w11" else "*.bin"):
                page.unlink()
    report("BUILT",name,round(time.monotonic()-time0,2),"s")

# Process long chains first, one writer per module or generated directory.
def priority(name):
    stem = paths[name].stem
    if stem=="T12Center":
        return 1800
    if stem in {"T12a","T12b","T12f"}:
        return 1000
    if stem.startswith("AlignG"):
        return paths[name].stat().st_size/3500
    if stem in {"W11MidPages","W11LeftPages"}:
        return 240
    if stem in old or stem in boxes or stem in tables:
        return 100
    return 5

critical={}
def span(name):
    if name not in critical:
        critical[name] = priority(name)+max(
            (span(sub) for sub in paths if name in deps[sub]),default=0)
    return critical[name]

order = sorted(paths,key=lambda n:(-span(n),n))
with ThreadPoolExecutor(max_workers=jobs) as pool:
    active = {}
    done = set()
    while order or active:
        for name in list(order):
            if len(active)>=jobs:
                break
            if deps[name]<=done:
                order.remove(name)
                active[pool.submit(build,name)] = name
        if not active:
            raise ValueError("dependency cycle")
        completed,_ = wait(active,return_when=FIRST_COMPLETED)
        for job in completed:
            job.result()
            done.add(active.pop(job))
assert len(done)==len(paths)
print("BUILT all",len(paths),"Sharp modules",round(time.monotonic()-started,2),"s",flush=True)
audit = Path(".lake","check-sharp-"+checkpoint+".lean")
audit.write_text("import "+module+"\n"+"".join("#check "+r+"\n#print axioms "+r+"\n" for r in roots))
run("lean","-s65536",audit)
print("REPLAY lean -j1 -s65536 --run Replay.lean",module,*roots,flush=True)
time0 = time.monotonic()
run("lean","-j1","-s65536","--run","Replay.lean",module,*roots)
print("PASS",checkpoint,len(roots),"theorems, standard axioms only",
      "replay",round(time.monotonic()-time0,2),"s, total",round(time.monotonic()-started,2),"s")
