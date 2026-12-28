"""Independent integer and word cross-check. No external dependencies."""
from ast import literal_eval
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from re import search

base = Path(__file__).resolve().parents[1]

def require(condition, description):
    if not condition:
        raise SystemExit(description)

def read(name):
    raw = (base / name).read_bytes()
    digest = sha256(raw).hexdigest()
    print(name, digest)
    return raw.decode('utf8')

q = read('lower/Q77.txt')
p = literal_eval(search(r'def Q : List ZPoint :=\s*(\[[\d\s(),-]+\])',
                       read('lower/lean/H32/Q77.lean'))[1])
require(q == ''.join(f'{x} {y}\n' for x,y in p), 'coordinate mismatch')
require(len(p) == len(set(p)) == 32, 'incorrect points')
w = read('word/W77.txt')
gates = literal_eval(search(r'def exampleWord : List Nat := (\[[\d\s,]+\])',
                           read('word/lean/H32/Word77.lean'))[1])
require(w == ' '.join(map(str, gates))+'\n', 'word mismatch')
require(len(gates) == 496 and gates.count(16) == 77, 'incorrect gate count')

def determinant(i,j,k):
    (a,b),(c,d),(e,f) = p[i],p[j],p[k]
    return a*d+c*f+e*b-b*c-d*e-f*a

labels = list(range(32))
triples = {t: abs(determinant(*t)) for t in combinations(labels,3)}
minimum = min(triples.values())
minimizers = [tuple(i+1 for i in t) for t,v in triples.items() if v == minimum]
require(len(triples) == 4960 and (minimum,minimizers) == (7599,[(16,17,31)]), 'minimum')
hist = [0]*16
pairs = set()
for i,j in combinations(labels,2):
    a = sum(determinant(i,j,k) > 0 for k in labels)
    b = sum(determinant(j,i,k) > 0 for k in labels)
    require(a+b == 30, 'degenerate pair')
    hist[min(a,b)] += 1
    if a == b:
        pairs.add((i,j))
require(hist == [3,6,9,12,15,18,21,24,28,32,34,40,47,53,77,77], 'histogram mismatch')
print('triples', len(triples), 'minimum', minimum, 'at (one-based)', *minimizers)
print('histogram', hist)
order = labels.copy()
edges,central = set(),set()
for g in gates:
    require(0 < g < 32, 'illegal gate')
    i,j = order[g-1:g+1]
    require(i < j, 'non-ascending swap')
    if g == 16:
        edges.add((i,j))
        for a,k in enumerate(order):
            if k in (i,j):
                continue
            require((determinant(i,j,k)>0) == (a>g), 'central sign mismatch')
            central.add(tuple(sorted((i,j,k))))
    order[g-1],order[g] = j,i
require(order == labels[::-1] and len(central)==2012 and edges==pairs, 'inconsistent endpoints')
print('word length',len(gates),'reversed',order==labels[::-1],'central edges',len(edges))
print('distinct central constraints',len(central),'checked incidences',30*len(edges))
print('PASS matching central signs and halving pairs')
