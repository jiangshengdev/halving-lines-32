"""Check source limits on the proposed index and verify packed file hashes."""
from subprocess import check_output
from pathlib import Path
from hashlib import sha256
import json
from pages import PAGES, ROOT, records

files = [Path(x) for x in check_output(['git','ls-files','-z']).decode().split('\0') if x]
sizes = [(f.stat().st_size, f) for f in files]
print('Tracked bytes',sum(n for n,_ in sizes),'largest',max(sizes))
if sum(n for n,_ in sizes) > 500*1024**2 or max(sizes)[0] > 100*1024**2:
    raise ValueError('source or blob over limit')
report = json.loads((ROOT/'pages.json').read_text())
if set(report['streams']) != records.keys():
    raise ValueError('incomplete page inventory')
for name,r in report['streams'].items():
    f = PAGES/(name+'.bin')
    if (f.relative_to(ROOT.parent) not in files or f.stat().st_size != r['packed_bytes']
            or sha256(f.read_bytes()).hexdigest() != r['packed_sha256']):
        raise ValueError(name)
