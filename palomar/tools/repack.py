"""Wrap verified H32 dictionaries in LZ4 blocks without changing a term."""
from pathlib import Path
from hashlib import sha256
import json
import sys
from pages import PAGES, ROOT, records, check
from codec import encode_block, decode_block

src = Path(sys.argv[1])
report = json.loads((src/'pages.json').read_text())
if report['source_commit'] != '9a024e1881e8d7b5cbaac44c51f5c0842595850a' or set(report['streams']) != records.keys():
    raise ValueError('unexpected generation run')
report['generation_commit'] = report['source_commit']
report['source_commit'] = sys.argv[2]
report['format'] = 'LZ4 block with u32le decoded length'
PAGES.mkdir(exist_ok=False)
for name,r in report['streams'].items():
    raw = (src/'H32/Pages'/(name+'.bin')).read_bytes()
    if len(raw) != r['packed_bytes'] or sha256(raw).hexdigest() != r['packed_sha256']:
        raise ValueError(name)
    check(name, raw)
    block = encode_block(raw)
    if decode_block(block) != raw:
        raise ValueError('round trip '+name)
    (PAGES/(name+'.lz4')).write_bytes(block)
    r.update(block_bytes=len(block), block_sha256=sha256(block).hexdigest())
print('Stored bytes',sum(r['block_bytes'] for r in report['streams'].values()))
(ROOT/'pages.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
