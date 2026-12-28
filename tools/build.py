"""Rebuild H30 and H32 from the locked sources and export the real-plane theorem."""
from hashlib import sha256
from pathlib import Path
from subprocess import run, check_output, Popen, PIPE, STDOUT
import json
import os
import re
import shutil
import time

from checks import (PY, ROOT, READ, compare, digest, expected, graph, manifest,
                    require, spec, validate)
from export import TARGET, write_export

FLAGS = ['-j1','-s65536','-DElab.async=false','-DautoImplicit=false','-DwarningAsError=true']


def call(*cmd, **opts):
    run(cmd, check=True, **opts)


def capture(*cmd):
    return check_output(cmd, text=True).strip()


def git(path, *args):
    return capture('git', '-C', path, *args)


def fetch(work):
    """Fetch each locked object by its full ID, as in the H30 source verifier."""
    packages = json.loads((work/'lake-manifest.json').read_bytes())['packages']
    for pkg in packages:
        name, rev, url = (pkg[k] for k in ('name', 'rev', 'url'))
        require(pkg['type'] == 'git' and re.fullmatch(r'[\w-]+', name)
                and re.fullmatch(r'[a-f0-9]{40}', rev)
                and re.fullmatch(r'https://github.com/leanprover(?:-community)?/[\w.-]+', url),
                'expected a pinned Lean dependency')
        path = work/'.lake/packages'/name
        path.mkdir(parents=True)
        print('Fetching', name, rev, flush=True)
        git(path, 'init','--quiet')
        git(path, 'remote','add','origin',url)
        git(path, 'fetch','--quiet','--no-tags','--depth=1','origin',rev)
        git(path, 'checkout','--quiet','--detach',rev)
    return packages


def check_deps(work, packages):
    for pkg in packages:
        path = work/'.lake/packages'/pkg['name']
        require(git(path,'rev-parse','HEAD') == pkg['rev']
                and not git(path,'status','--porcelain','--untracked-files=no'),
                'changed dependency ' + pkg['name'])
    require((work/'lake-manifest.json').read_bytes() == (ROOT/'lean/lake-manifest.json').read_bytes(),
            'Lake changed the lock file')


def transcript(*cmd):
    rows = []
    with Popen(cmd, stdout=PIPE, stderr=STDOUT, encoding='utf8') as p:
        for row in p.stdout:
            print(row, end='', flush=True)
            rows.append(row)
        require(p.wait() == 0, 'nonzero exit in ' + str(cmd[:6]))
    text = ''.join(rows)
    require(not re.search(r'PANIC|uncaught exception|error:|<not imported>|declaration uses .sorry.',text),
            'unexpected diagnostic')
    return text


def check_sharp(text):
    start = 'Kernel replay from an empty environment, '
    pre, body = text.split(start)
    direct = pre[pre.index('H30.halving_lines_30_exact :'):].split('REPLAY lean')[0]
    validate('h30', direct, start + body.split('PASS ')[0])
    records = sorted(x for x in text.splitlines(True) if x.startswith(('INPUT ','SOURCE ')))
    require(''.join(records) == expected('h30','generated'), 'H30 generated streams')
    built = re.findall(r'^BUILT (Sharp\.\w+) ', text, re.M)
    require(len(built) == 177 and sorted(built) ==
            sorted('Sharp.'+p.stem for p in (ROOT/'lean/Sharp').glob('*.lean')), 'incomplete H30 build')
    require('PASS exact 98 theorems' in body, 'missing H30 completion marker')
    print('PASS H30 full replay, 98 roots and 32482 declarations', flush=True)


def generate(base, out):
    upper = base/'upper'
    for script in ('phases/more.py','left11.py','phases/grid.py','phases/rate.py','eleven78.py'):
        call(*PY, upper/script, out)
    call(*PY, upper/'eleven78.py', out, '--cut')
    call(*PY, 'Sharp/Gen/weights.py','--data-only','W10_9_8')
    call(*PY, upper/'ten78.py')
    call(*PY, upper/'check-bridge.py', out)


def ordered_literals(path):
    pages = READ.findall(path.read_text())
    h, size = sha256(), 0
    for name in pages:
        page = path.parent/name
        require(page.resolve().is_relative_to(path.parent.resolve()), 'invalid page path')
        data = page.read_bytes()
        size += len(data)
        h.update(len(data).to_bytes(8,'little'))
        h.update(data)
    return len(pages), size, h.hexdigest()


def verify_generated(base, out):
    local, sharp = graph(base, out)
    records, numbers = [], set()
    for mod, (directory, rel) in local.items():
        file = directory/rel
        if directory == out:
            records.append('SOURCE ' + digest(file) + ' ' + str(rel))
            require(file.read_bytes() == (base/'certificates'/rel).read_bytes(),
                    'generated source differs ' + mod)
        n, size, key = ordered_literals(file)
        if n:
            records.append(f'INPUT {mod} {n} {size} {key}')
            numbers.add(mod)
    require(sorted(records) == expected('h32','generated').splitlines(), 'H32 numeral streams')
    for family in ('more', 'Left11', 'grid', 'Full11', 'Ban11'):
        declared = (out/(family+'.modules')).read_text().splitlines()
        require(declared and len(set(declared)) == len(declared) and
                all('H32.'+k in local for k in declared), 'missing family ' + family)
    for row in sorted(records):
        print(row)
    print('PASS H32 regenerated 70 sources, 67 streams, 1633 pages, 1630258560 bytes', flush=True)
    return local, sharp, numbers


def compile_h32(base, out):
    local, sharp, numbers = verify_generated(base, out)
    for mod in sharp:
        path = Path('.lake/build/lib/lean',*mod.split('.')).with_suffix('.olean')
        require(path.is_file(), 'missing shared proof ' + mod)
    require(not (out/'Sharp').exists(), 'shadowing the H30 library')
    require(not any(out.rglob('*.olean')), 'compiled files in new H32 output')
    call('lean','-c',out/'reader.c','H28/Finite/DataLoader.lean')
    call('leanc','-O3','-DLEAN_EXPORTING','-fPIC','-shared',out/'reader.c','-o',out/'reader.so')
    for i, (mod, (directory, rel)) in enumerate(local.items(), 1):
        src, obj = directory/rel, out/rel.with_suffix('.olean')
        dyn = ['--load-dynlib='+str(out/'reader.so')] if mod in numbers else []
        t = time.monotonic()
        call('lean',*FLAGS,*dyn,'-R',directory,'-o',obj,src)
        require(obj.is_file() and obj.stat().st_size > 0, 'missing object '+mod)
        print(f'BUILT {i}/{len(local)} {mod} {time.monotonic()-t:.2f}s', flush=True)


def check_dependencies32(base):
    module, root, *_ = spec('h32')
    expected_text = expected('h32','dependencies')
    lines = expected_text.splitlines()
    tests = []
    for line in lines[1:]:
        verb, name = line.split()
        tests.append({'uses':'+','excludes':'-'}[verb]+name)
    require(len(tests) == 60 and tests.count('-sorryAx') == 1, 'dependency test count')
    observed = transcript('lean','-j1','-s65536','-DwarningAsError=true','--run',
                          base/'upper/Dependency32.lean',module,root,*tests)
    require(observed == expected_text, 'single-root closure differs')


def replay_h32(base, out):
    module, *roots = spec('h32')
    script = out/'Check32.lean'
    template = compare()
    script.write_text('import '+module+'\n'+template+
                      ''.join(f'#check {r}\n#print axioms {r}\n' for r in roots))
    direct = transcript('lean',*FLAGS,script)
    require(direct == expected('h32','exact-audit'), 'H32 printed types or axioms differ')
    check_dependencies32(base)
    print('REPLAY',module,len(roots),'roots from an empty kernel environment',flush=True)
    replay = transcript('lean','-j1','-s65536','--run','Replay.lean',module,*roots)
    validate('h32',direct,replay)
    print('PASS H32 full replay, 190 roots and 41055 declarations',flush=True)


def challenge(directory):
    # This isolated, temporary specification is compiled only after the actual
    # proof replays. Its deliberate hole never enters Solution or either replay.
    require(spec('h32')[1] == TARGET, 'wrong export root')
    statement = compare().split('example : ')[1].split(' := H32.')[0]
    text = ('module\npublic import Mathlib.Basic.Real.Basic\n'
            'public import Mathlib.Data.Finset.Card\npublic section\nopen scoped Classical\n'
            'theorem ' + TARGET + ' : ' + statement + ' := by sorry\n')
    src = directory/'Challenge.lean'
    src.write_text(text)
    print('Compiling the isolated comparator specification (one expected placeholder warning)',flush=True)
    call('lean','-j1','-R',directory,'-o',directory/'Challenge.olean',src)


def notices(work, dest, packages):
    notes = dest/'notices'
    notes.mkdir()
    for rel in ('LICENSE','NOTICE.md','audit/dependencies.md'):
        shutil.copyfile(ROOT/rel, notes/Path(rel).name)
    prefix = Path(capture('lean','--print-prefix'))
    for name in ('LICENSE','LICENSES'):
        shutil.copyfile(prefix/name,notes/('lean-'+name))
    for pkg in packages:
        name = pkg['name']
        license = work/'.lake/packages'/name/'LICENSE'
        require(digest(license) in (notes/'dependencies.md').read_text(), 'license mismatch '+name)
        shutil.copyfile(license,notes/(name+'-LICENSE'))


def prepare(base, dest, files):
    for name, key in files.items():
        src, target = ROOT/name, base/name
        target.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(src,target)
        require(digest(target) == key, 'changed input ' + name)
    work = base/'lean'
    os.chdir(work)
    packages = fetch(work)
    check_deps(work,packages)
    require(not (work/'.lake/build').exists(), 'nonempty build directory')
    call('lake','build','H30','H30.Lower70','H28.Finite.DataLoader')
    check_sharp(transcript(*PY,'sharp.py','exact'))
    out = work/'.lake/proof32'
    (out/'H32').mkdir(parents=True)
    os.environ['LEAN_NUM_THREADS'] = '1'
    generate(base,out)
    os.environ['LEAN_PATH'] = str(out)+os.pathsep+capture('lake','env','printenv','LEAN_PATH')
    compile_h32(base,out)
    replay_h32(base,out)
    # Only the freshly generated, now checked pages inside the temporary
    # directory are dispensable. The export reads compiled objects only.
    for src in (out/'H32').glob('*.lean'):
        for name in READ.findall(src.read_text()):
            page = src.parent/name
            require(page.resolve().is_relative_to((out/'H32').resolve()), 'page outside build')
            page.unlink(missing_ok=True)
    for name, key in files.items():
        require(digest(base/name) == key, 'modified input '+name)
    check_deps(work,packages)
    dest.mkdir()
    notices(work,dest,packages)
    challenge(out)
    write_export(out,dest,'H32.Exact77')
    (dest/'source.sha256').write_text(digest(ROOT/'SHA256SUMS')+'\n')
    paths = sorted(f for f in dest.rglob('*') if f.is_file())
    (dest/'export.sha256').write_text(''.join(f'{digest(p)}  {p.relative_to(dest)}\n' for p in paths))
    print((dest/'export.sha256').read_text(),flush=True)
    print('PASS source replays and export. Both export kernel checks are separate.', flush=True)
    os.environ.pop('LEAN_PATH',None)
    os.chdir(ROOT)
