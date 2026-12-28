#!/usr/bin/env python3
"""Suggest short kernel-checkable certificates for H30.Join.smallOK.

Read Sharp/JoinData.lean. Each row is a positive disjunction of first-face
mask constraints, with a small number of distinct score levels. For each
level enumerate the inclusion-minimal sets of unoccupied bits that would
falsify that disjunction. Propose a Bellman bound under each such ban.
Enlarge the shift caps whenever a single certificate can cover several
rows. The Lean proof checks both inclusion and coverage, so this search
and the optimizer are outside the trusted chain.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations
from pathlib import Path
import re
import sys
import json

sys.dont_write_bytecode = True
root = Path(__file__).resolve().parent.parent


def data():
    source = (root / 'JoinData.lean').read_text(encoding='utf-8')
    for row in source.split('def smallOK', 1)[0].split('\n  ⟨')[1:]:
        k, a, e, x, lo, hi = json.loads('[' + row.split(',[\n')[0] + ']')
        entries = [(int(u), int(v)) for u,v in re.findall(r'⟨(\d+),(\d+),', row)]
        x = tuple(x)
        y = tuple(k-t for t in reversed(x))
        yield (k, a, e), x, y, lo, hi, entries


def bits(m):
    while m:
        yield (m & -m).bit_length() - 1
        m &= m - 1


def bans(entries, s):
    out = [0]
    for u, v in entries:
        if v < s:
            continue
        nxt = set()
        for h in out:
            if h & u:
                nxt.add(h)
            else:
                nxt.update(h | (1 << b) for b in bits(u))
        out = [q for q in sorted(nxt) if not any(q != w and (q & w) == w for w in nxt)]
    return out


@lru_cache(None)
def asc(k):
    order = list(permutations(range(k)))
    rank = {p: j for j,p in enumerate(order)}
    return [None] + [[rank[p[:i-1] + (p[i], p[i-1]) + p[i+1:]]
                      if p[i-1] < p[i] else -1 for p in order]
                     for i in range(1,k)]


@lru_cache(256)
def suffix(k, cols):
    if not cols:
        leaf = bytes(len(asc(k)[1])-1) + bytes([32])
        return leaf, leaf
    low, steps = cols[0]
    u,v = map(bytearray, suffix(k, cols[1:]))
    arcs = [(asc(k)[i], gain) for i, gain in steps]
    for r in range(len(u)-1,-1,-1):
        for dst, gain in arcs:
            j = dst[r]
            if j < 0:
                continue
            if u[j] + gain > u[r]:
                u[r] = u[j] + gain
            if v[j] + gain > v[r]:
                v[r] = v[j] + gain
        if low:
            j = asc(k)[low][r]
            if j >= 0 and u[j] > v[r]:
                v[r] = u[j]
    return bytes(u), bytes(v)


@lru_cache(None)
def bound(key, x, y, ban):
    k, a, e = key
    cols = []
    for d, rev in [(d, False) for d in range(a,16)] + [(d, True) for d in range(15,11,-1)]:
        caps, j = (y,d-12) if rev else (x,d-a)
        cap = caps[j] if j < len(caps) else k
        low = 0
        steps = []
        for i in range(1, min(k,cap)):
            g = d + i
            score = int(13 <= g <= 15)
            if g == 12:
                if e and not rev:
                    low = i
            elif not (score and not rev and (1 << (8*(g-13) + i)) & ban):
                steps.append((i,score))
        if steps or low:
            cols.append((low, tuple(steps)))
    return max(0, suffix(k, tuple(cols))[e][0] - 32)


def choose(key, ban, needs):
    """Prefer common suffixes, first separating actual score levels."""
    k, a, e = key
    full = (k,) * len(next(iter(needs))[0])
    lift = lambda us: tuple(map(max, zip(*us)))
    x = lift(x for x,y in needs)
    y = lift(y for x,y in needs)
    for xx,yy in [(full, full),(full,y),(x,full),(x,y)]:
        b = bound(key, xx, yy, ban)
        if b < min(needs.values()):
            yield k, a, e, xx, yy, ban, b
            return
    if len(needs) == 1:
        raise ValueError((key, ban, needs, b))
    scores = sorted(set(needs.values()))
    if len(scores) > 1:
        for s in scores:
            yield from choose(key, ban, {xy:v for xy,v in needs.items() if v==s})
        return
    coords = [list(col) for col in zip(*[x + y for x,y in needs])]
    i = max(range(len(coords)), key=lambda j: max(coords[j]) - min(coords[j]))
    cut = min(max(coords[i])-1, sorted(coords[i])[len(needs)//2])
    for small in [True, False]:
        sub = {xy:s for xy,s in needs.items() if ((xy[0]+xy[1])[i] <= cut) == small}
        yield from choose(key, ban, sub)


def dominate(row, other):
    k,a,e,x,y,ban,b = row
    u,v,w,left,right,z,p = other
    return (k,a,e) == (u,v,w) and (ban & z) == ban and b <= p and all(
        h >= l for h,l in zip(x+y,left+right))


def prune(rows):
    unique = list(dict.fromkeys(rows))
    return [row for row in unique if not any(other != row and dominate(other,row)
                                             for other in unique)]


def suggestions():
    requests = defaultdict(dict)
    split = []
    for key, x, y, lo, hi, entries in data():
        freq = Counter(b for u,v in entries for b in bits(u))
        for s in range(lo,hi+1):
            for ban in bans(entries,s):
                freq.update(bits(ban))
                need = requests[key,ban]
                need[x,y] = min(s,need.get((x,y),s))
        split.append(sorted(freq, key=lambda b:(-freq[b],b)))
    answers = defaultdict(list)
    for (key,ban), needs in sorted(requests.items()):
        answers[key].extend(choose(key,ban,needs))
    return {key:prune(rows) for key,rows in answers.items()},split


def tag(key):
    return '_'.join(map(str,key))


def serial(row):
    k,a,e,x,y,ban,price = row
    return f'⟨{k},{a},{e},{list(x)},{list(y)},{ban},{price}⟩'


def plan(answers, split):
    out = ['import Sharp.LocalSmall',
           '', '/- Generated by Sharp/Gen/localSmall.py. -/',
           'namespace H30.Join.LocalSmall','']
    for key, rows in answers.items():
        out.append(f'def plans{tag(key)} : List Ticket := [')
        out.append(',\n'.join('  '+serial(row) for row in rows)+']\n')
    out.append('def plans : List Ticket :=\n  '+
               ' ++ ('.join('plans'+tag(key) for key in answers)+')'*(len(answers)-1)+'\n')
    out.append('def tests : List (List Nat) := [')
    out.append(',\n'.join('  '+str(bits) for bits in split)+']\n')
    out.extend(['set_option maxHeartbeats 0 in',
                'set_option maxRecDepth 8192 in',
                'theorem planned : batch plans smallTable tests = true := by decide +kernel',
                '', 'end H30.Join.LocalSmall'])
    (root / 'LocalSmallPlan.lean').write_text('\n'.join(out)+'\n',encoding='utf-8')


def packets(answers, source=True):
    from box import Builder
    proofs = ['import Sharp.BoxPath','import Sharp.LocalSmallPlan']
    names = sorted(set(key[0] for key in answers))
    proofs.extend('import Sharp.LocalSmallBan'+str(n) for n in names)
    proofs.extend(['', '/- Generated by Sharp/Gen/localSmall.py. -/',
                   'namespace H30.Join.LocalSmall',
                   'set_option maxHeartbeats 0',
                   'set_option maxRecDepth 8192',
                   'theorem valid {k a e x y u p}',
                   '    (t : H30.Cert.BoxProof k a 12 e x y u p) :',
                   '    Ticket.Proven ⟨k,a,e,x,y,u,p⟩ := by',
                   '  intro hs path caps low zero no',
                   '  exact t.bound path caps low zero no',''])
    for n in names:
        name = 'LocalSmallBan'+str(n)
        builder = Builder(name,source=source)
        for key, rows in answers.items():
            if key[0] != n: continue
            t = tag(key)
            line = f'theorem cert{t} : tickets plans{t} :=\n'
            for i,row in enumerate(rows):
                k,a,e,x,y,ban,p = row
                proof = f'coupon{t}_{i}'
                value = builder.add(proof,k,a,12,e,x,y,ban,p)
                if value != p:
                    raise ValueError((row,value))
                line += f'  issue (valid H30.Cert.{name}.{proof}) (\n'
            proofs.extend([line + '  nil' + ')' * len(rows), ''])
        builder.finish()
    sections = ['cert'+tag(key) for key in answers]
    proofs.extend(['theorem allTickets : tickets plans :=',
                   '  append '+' (append '.join(sections[:-1])+' '+sections[-1]+')'*(len(sections)-2),
                   '', 'end H30.Join.LocalSmall','',
                   'theorem H30.Join.small_verified : H30.Join.smallOK :=',
                   '  H30.Join.LocalSmall.batch_sound H30.Join.LocalSmall.planned H30.Join.LocalSmall.allTickets'])
    if source:
        (root / 'LocalSmallDone.lean').write_text('\n'.join(proofs)+'\n',encoding='utf-8')


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument('--data-only',action='store_true')
    args = parser.parse_args()
    answers, split = suggestions()
    print({key:len(rows) for key,rows in answers.items()},flush=True)
    print(len(split),sum(map(len,answers.values())),bound.cache_info(),suffix.cache_info(),flush=True)
    if not args.data_only: plan(answers, split)
    packets(answers,source=not args.data_only)
