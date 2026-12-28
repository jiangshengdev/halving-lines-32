"""Small, deterministic tests of the public package. No cached proof required."""
from hashlib import sha256
from pathlib import Path
from subprocess import run, check_output
import json
import os
import re
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'upper'))
from check_statement import compare
from replay_audit import audit, ALLOWED

PY = [sys.executable, '-B', '-S']
IMPORT = re.compile(r'^(?:public )?(?:meta )?import\s+([\w.]+)', re.M)
READ = re.compile(r'(?:readLE|priceLE)% "([^"\n]+)"')
BATCH = {
    'h30': ('lean/Sharp/exact.roots', 98, 32482, 4, 177, 38, 1902, 3123400320,
            'afa6dbdca317619103fc46c3c4a8c65d68e2150225e5b8b639accb4c0dda4b0c'),
    'h32': ('upper/exact.roots', 190, 41055, 9, 70, 67, 1633, 1630258560,
            '18aec977eabdaa3ceaa7e6cd657e3ebce1120698294e191828aa1e020f8b14d2')
}


def require(value, msg):
    if not value:
        raise ValueError(msg)


def digest(file):
    h = sha256()
    with Path(file).open('rb') as f:
        for chunk in iter(lambda: f.read(1024*1024), b''):
            h.update(chunk)
    return h.hexdigest()


def manifest(base, name):
    entries = {}
    for line in (base / name).read_text().splitlines():
        key, n = line.split('  ', 1)
        p = Path(n)
        require(not p.is_absolute() and '..' not in p.parts and str(p) == n and n not in entries, n)
        require(not (base / p).is_symlink() and (base / p).resolve().is_relative_to(base), n)
        require(digest(base / p) == key, 'digest mismatch for ' + n)
        entries[n] = key
    return entries


def snapshot():
    files = manifest(ROOT, 'SHA256SUMS')
    require('SHA256SUMS' not in files, 'invalid self reference')
    if (ROOT / '.git').exists():
        tracked = check_output(['git', '-C', ROOT, 'ls-files', '-z']).decode().split('\0')[:-1]
        require(set(tracked) == set(files) | {'SHA256SUMS'}, 'manifest differs from the Git index')
    require(all(not s.endswith(('.olean', '.so', '.log', '.ir', '.a', '.o')) for s in files),
            'precompiled or transient files')
    print('Snapshot:', len(files), 'sealed files', digest(ROOT/'SHA256SUMS'), flush=True)
    return files


def spec(group):
    return (ROOT / BATCH[group][0]).read_text().split()


def expected(group, name):
    return (ROOT / 'audit' / group / (name + '.txt')).read_text()


def validate(group, direct, replay):
    _, count, size, empty, *_, key = BATCH[group]
    module, *roots = spec(group)
    require(len(roots) == count, group + ' root count')
    require(audit(direct+replay, roots) == (count, size, sorted(ALLOWED), key), 'wrong kernel receipt')
    report = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",
                        direct, re.M)
    require([name for name, _ in report] == roots, 'direct axiom report order')
    lines = replay.splitlines()
    require(len(lines) == count+1, 'extra replay lines')
    require(sum(line.endswith('[]') for line in lines) == empty, 'wrong axiom-free count')
    for (name, axes), line in zip(report, lines[1:], strict=True):
        require(set(axes.split(', ')) == set(line.split('#[')[1][:-1].split(', ')), 'axiom mismatch ' + name)
    require(direct == expected(group, 'exact-audit'), 'direct check differs for ' + module)
    require(replay == expected(group, 'exact-replay'), 'replay differs for ' + module)


def controls(group):
    direct, replay = (expected(group, 'exact-'+key) for key in ('audit', 'replay'))
    validate(group, direct, replay)
    rows = replay.splitlines(keepends=True)
    mutations = [
        (direct.replace('Quot.sound', 'sorryAx', 1), replay),
        (direct, replay.replace('Quot.sound', 'sorryAx', 1)),
        (direct, ''.join(rows[:-1])),
        (direct, ''.join(rows[:-1] + rows[-2:-1])),
        (direct, ''.join(rows[:-2] + rows[-1:] + rows[-2:-1])),
        (direct, replay+replay)
    ]
    for a, b in mutations:
        try:
            validate(group, a, b)
        except ValueError:
            continue
        raise ValueError('Accepted a corrupted receipt')
    print(group, 'reference outputs and six negative controls checked', flush=True)


def inventory(group):
    _, _, _, _, sources, streams, pages, size, _ = BATCH[group]
    base = ROOT / ('lean' if group == 'h30' else 'certificates')
    generated = expected(group, 'generated').splitlines()
    names, inputs, total, nbytes = set(), {}, 0, 0
    for line in generated:
        if line.startswith('SOURCE '):
            _, key, filename = line.split()
            require(filename not in names and digest(base/filename) == key, filename)
            names.add(filename)
        else:
            tag, mod, n, m, key = line.split()
            require(tag == 'INPUT' and mod not in inputs and re.fullmatch('[0-9a-f]{64}',key), mod)
            require(int(n) > 0 and int(m) > 0, mod)
            inputs[mod] = int(n)
            total += int(n)
            nbytes += int(m)
    observed = {}
    for name in names:
        src = base / name
        count = len(READ.findall(src.read_text()))
        if count:
            observed[src.stem if group == 'h30' else 'H32.' + src.stem] = count
    require(observed == inputs, 'unmatched numeral reads')
    require((len(names), len(inputs), total, nbytes) == (sources, streams, pages, size),
            'incomplete generated inventory')
    print(group, sources, 'source hashes,', streams, 'streams,', pages, 'page references,', size, 'expected bytes')


def graph(base, cert):
    # Return a topological order with the unique source path and module root.
    roots = [base / folder for folder in ('upper/lean','lower/lean','word/lean','upper32','word')] + [cert]
    seen, stack, sharp, local = set(), set(), set(), {}
    def visit(mod):
        if mod in seen:
            return
        require(mod not in stack, 'import cycle ' + mod)
        stack.add(mod)
        rel = Path(*mod.split('.')).with_suffix('.lean')
        shared = mod.startswith('Sharp.')
        folders = [base / 'lean'] if shared else roots
        matches = [p for p in folders if (p / rel).is_file()]
        require(len(matches) == 1, 'missing or ambiguous module ' + mod)
        directory = matches[0]
        for dep in IMPORT.findall((directory / rel).read_text()):
            if dep.startswith(('Sharp.', 'H32.')) or dep in ('FromSweep','FiniteReversal'):
                visit(dep)
            else:
                require(dep.startswith(('H28.', 'H30.', 'Mathlib.', 'Init.', 'Lean.'))
                        or dep in ('H30','Lean','Std'), 'unexpected import ' + dep)
        if shared:
            sharp.add(mod)
        else:
            local[mod] = directory, rel
        stack.remove(mod)
        seen.add(mod)
    visit(spec('h32')[0])
    require((len(sharp), len(local)) == (174,162), 'unexpected import closure')
    return local, sharp


def source_map():
    files = manifest(ROOT, 'audit/h32/modules.sha256')
    base = manifest(ROOT, 'audit/h30/modules.sha256')
    require(len(files) == 162 and len(base) == 272, 'wrong source map size')
    local, sharp = graph(ROOT, ROOT/'certificates')
    require({str((d/r).relative_to(ROOT)) for d,r in local.values()} == set(files), 'unexpected H32 files')
    rows = (ROOT/'audit/h32/roots.tsv').read_text().splitlines()[1:]
    for pos, (row, root) in enumerate(zip(rows, spec('h32')[1:], strict=True),1):
        order, name, mod, path, line, key = row.split('\t')
        require(int(order) == pos and root == name and digest(ROOT/path) == key, 'root index ' + name)
        require(mod in sharp or mod in local, 'unreachable module ' + mod)
        require(path.endswith('/'+mod.replace('.', '/')+'.lean'), path)
        declaration = (ROOT/path).read_text().splitlines()[int(line)-1]
        match = re.match(r'theorem (\S+)', declaration)
        require(match and (root == match[1] or root.endswith('.'+match[1])), 'declaration location ' + root)
    print('Checked the 190-row index, 162 local and 174 shared modules in the import graph')


def quick():
    pin = (ROOT/'lean/lean-toolchain').read_text().strip()
    packages = json.loads((ROOT/'lean/lake-manifest.json').read_text())['packages']
    require(pin == 'leanprover/lean4:v4.37.0' and len(packages) == 9, 'toolchain or lock file')
    require([s['rev'] for s in packages if s['name']=='mathlib'] ==
            ['b19a33db3379b26e9dd8e640ee93c4f0548fca0a'], 'Mathlib revision')
    os.chdir(ROOT/'lean')
    compare()
    os.chdir(ROOT)
    for group in BATCH:
        controls(group)
        inventory(group)
    source_map()
    for args in (['lower/check.py','lower/Q77.txt','77'], ['lower/audit77.py'],
                 ['lower/catalogue77.py'], ['upper/check-bridge.py','certificates']):
        run([*PY,*args], check=True)
    with TemporaryDirectory() as tmp:
        sweep = Path(tmp)/'sweep'
        run(['g++','-std=c++20','-O2','lower/sweep77.cpp','-o',sweep], check=True)
        with (ROOT/'lower/Q77.txt').open('rb') as points:
            run([sweep], stdin=points, check=True)
    print('PASS quick checks. No new kernel replay claimed.', flush=True)
