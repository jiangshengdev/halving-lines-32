"""Losslessly pack/unpack the 67 H32 literal streams, checking the original hashes.

Tables contain bytes in permutation rank order. Repeated factorial-sized
intervals share storage. No mathematical check depends on this script.
"""
from hashlib import sha256
from pathlib import Path
from struct import Struct
import argparse
import re

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "H32"
PAGES = SOURCE / "Pages"
WORD = Struct("<I")
records = {row[1].removeprefix("H32."): row[2:] for row in map(str.split, (ROOT.parent / "audit/h32/generated.txt").read_text().splitlines())
           if row and row[0] == "INPUT"}
if len(records) != 67:
    raise ValueError("Expected 67 certificate streams")


def keys(name):
    return re.findall(r'(?:readLE|priceLE)% "([^"\n]+)"', (SOURCE/(name+".lean")).read_text())


def encode(name, width, inputs):
    nodes = {}
    body = bytearray()
    put = lambda n: body.extend(WORD.pack(n))
    def node(k):
        if k not in nodes:
            nodes[k] = len(nodes)
            if isinstance(k, bytes):
                put(len(k))
                body.extend(k)
            else:
                put(0)
                put(k[0])
                put(k[1])
        return nodes[k]

    def join(xs):
        if len(xs) == 1:
            return xs[0]
        mid = len(xs)//2
        return node((join(xs[:mid]), join(xs[mid:])))

    def page(data):
        ids = [node(data[i:i+width]) for i in range(0, len(data), width)]
        for fan in (7,8,9,10):
            ids = [join(ids[i:i+fan]) for i in range(0,len(ids),fan)]
        return join(ids)
    roots = [(p, page((inputs/p).read_bytes())) for p in keys(name)]
    put(len(roots))
    for p, i in roots:
        b = p.encode("ascii")
        put(len(b))
        body.extend(b)
        put(i)
    return WORD.pack(len(nodes)) + body


def check(name, data):
    pos = 0
    def read(n):
        nonlocal pos
        pos += n
        if pos > len(data):
            raise ValueError("Short page")
        return data[pos-n:pos]
    def word():
        return WORD.unpack(read(4))[0]
    nodes = []
    for i in range(word()):
        n = word()
        if n:
            nodes.append(read(n))
        else:
            a,b = word(),word()
            if max(a,b) >= i:
                raise ValueError("Not a backward reference")
            nodes.append((a,b))
    def expand(i, out):
        x = nodes[i]
        if isinstance(x, bytes):
            out.extend(x)
        else:
            expand(x[0], out)
            expand(x[1], out)
    names = keys(name)
    digest = sha256()
    size = 0
    if word() != len(names) or len(set(names)) != len(names):
        raise ValueError("Wrong key count")
    for k in names:
        if read(word()).decode('ascii') != k:
            raise ValueError("Wrong input key")
        buf = bytearray()
        expand(word(), buf)
        size += len(buf)
        digest.update(len(buf).to_bytes(8,"little"))
        digest.update(buf)
    if pos != len(data) or [str(len(names)), str(size), digest.hexdigest()] != records[name]:
        raise ValueError("Changed input stream " + name)
    print(name,len(names),size,len(data),len(nodes),digest.hexdigest(),flush=True)
    return len(names),size,len(data)


if __name__ == '__main__':
    from codec import encode_block, decode_block
    parser = argparse.ArgumentParser()
    parser.add_argument('--pack',type=Path,help='directory of regenerated H32 source files and literal streams')
    parser.add_argument('names',nargs='*')
    args = parser.parse_args()
    names = args.names or sorted(records)
    totals = []
    for name in names:
        if name not in records:
            raise ValueError(name)
        dest = PAGES/(name+".lz4")
        if args.pack:
            PAGES.mkdir(exist_ok=True)
            data = encode(name, 360 if "11Step" in name else 720, args.pack)
            check(name,data)
            dest.write_bytes(encode_block(data))
        else:
            totals.append(check(name,decode_block(dest.read_bytes())))
    if not args.pack and not args.names:
        n,s,t = map(sum,zip(*totals))
        if (n,s) != (1633,1630258560):
            raise ValueError("Incomplete streams")
        print("Matched",n,"literal reads,",s,"bytes,",t,"packed bytes")
