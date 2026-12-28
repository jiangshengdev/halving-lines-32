"""Generate only H32 numerical inputs from pinned sources."""
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory
import os
import sys
import json
import time
from pages import records, encode, check, keys, PAGES, ROOT
BASE = ROOT.parent
sys.path.insert(0, str(BASE/'tools'))
from build import generate, verify_generated, READ
from checks import digest

ORIGINAL = '5e5b24360fdceff12190b96bad8b2d2a25629fcd'
RECORDS = '93c25284cdeb7ddbaea95c9cd28e9db1697eed4879abbfa32e4c03766b815cdd'


def validate_inputs():
    if digest(BASE/'audit/h32/generated.txt') != RECORDS:
        raise ValueError('wrong H32 manifest')
    for name, (count, _, _) in records.items():
        original = (BASE/'certificates/H32'/(name+'.lean')).read_text()
        paths = keys(name)
        if paths != READ.findall(original) or len(set(paths)) != int(count):
            raise ValueError('wrong stream keys '+name)
        if any(Path(p).is_absolute() or '..' in Path(p).parts for p in paths):
            raise ValueError('nonlocal path')


def main():
    validate_inputs()
    revision = check_output(['git','rev-parse','HEAD'], cwd=BASE, text=True).strip()
    report = dict(source_commit=revision, original_commit=ORIGINAL,
                  input_manifest_sha256=RECORDS, streams={})
    PAGES.mkdir(exist_ok=False)
    start = time.monotonic()
    with TemporaryDirectory() as d:
        out = Path(d)
        (out/'H32').mkdir()
        os.chdir(BASE/'lean')
        generate(BASE, out)
        verify_generated(BASE, out)
        print('Generation and verification seconds', time.monotonic()-start)
        for name in sorted(records):
            width = 360 if '11Step' in name else 720
            packed = encode(name, width, out/'H32')
            if len(packed) > 1024**2:
                other = encode(name, 120, out/'H32')
                if len(other)*5 < len(packed)*4:
                    packed, width = other, 120
            n, size, length = check(name, packed)
            dest = PAGES/(name+'.bin')
            dest.write_bytes(packed)
            report['streams'][name] = dict(keys=n, input_bytes=size,
                input_sha256=records[name][2], packed_bytes=length,
                packed_sha256=digest(dest), leaf_bytes=width)
    rows = report['streams'].values()
    print('Total bytes',sum(r['packed_bytes'] for r in rows),
          'largest', max(r['packed_bytes'] for r in rows))
    (ROOT/'pages.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')


if __name__ == '__main__':
    main()
