"""Small arithmetic and mask audit, independent of the proof generators.

The projected score bounds and final mask lists here are *inputs*. Only the
Lean replay discharges their coverage on the ascending permutation paths.
"""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations_with_replacement, product
from math import comb, prod
from pathlib import Path
import argparse
import re

def require(x):
    if not x:
        raise ValueError('failed check')

def charge(k,m,l,r):
    return comb(k,2) + k*m - comb(max(k-l,0),2) - comb(max(k-r,0),2)

def first():
    start,kept=Counter(),Counter()
    for a,b,c in combinations_with_replacement(range(14),3):
        m=29-a-b-c
        if m not in (0,1):
            continue
        for low in product(range(2),repeat=6):
            if m+sum(low)>1:
                continue
            start[m]+=1
            sizes=(a,b,c)
            prices=[]
            for i,k in enumerate(sizes):
                x,y=sizes[i-1],sizes[(i+1)%3]
                e,f=low[2*i:2*i+2]
                if (x==13 and e) or (y==13 and f):
                    break
                l,r=max(16-x-m,3+f),max(16-y-m,3+e)
                missing=max(0,k+2+max(e,f)-l-r)
                if l>r:
                    l+=missing
                else:
                    r+=missing
                prices.append(charge(k,m,l,r))
            if len(prices)!=3 or sum(prices)<(99,116)[m]:
                continue
            kept[sizes]+=1
            require(m==0)
            if a==8:
                require(prices[0]<=24 and prices[0]+33+41<99)
    require(start=={0:98,1:16})
    require(kept=={(8,10,11):7,(9,9,11):7,(9,10,10):7})
    print('FIRST m counts',dict(start),'survivors',dict(kept))

def second():
    start,raw,kept=Counter(),Counter(),Counter()
    for size in product(range(12),repeat=3):
        m=26-sum(size)
        if m not in (0,1):
            continue
        for low in product(range(2),repeat=3):
            if m+sum(low)>1:
                continue
            start[m]+=1
            t=u=58-16*m
            for i,k in enumerate(size):
                left,right=size[i-1],size[(i+1)%3]
                l,r=[max(15-x-m,4+low[i]) for x in (left,right)]
                require(l+r>=k+3+low[i])
                n=charge(k,m,l,r)
                t+=n
                if k==8 and {left,right}=={7,11} and m==0:
                    n=min(24,n)
                u+=n
            key=tuple(sorted(size))
            if t>=147:
                raw[key]+=1
            if u>=147:
                require(m==0)
                kept[key]+=1
    require(set(raw)-set(kept)=={(7,8,11)})
    require(set(kept)=={(8,9,9),(8,8,10)})
    print('SECOND ordered m counts',dict(start),'raw',dict(raw),'after scalar',dict(kept))

def read_grids(paths):
    grids={}
    digest=sha256()
    sources=sorted(p for d in paths for p in (d/'H32').glob('G26*.lean'))
    for file in sources:
        text=file.read_text()
        digest.update(file.name.encode()+b'\0'+sha256(file.read_bytes()).digest())
        cfg=tuple(map(int,re.search(r'def cfg : Board := ⟨([0-9,]+)⟩',text)[1].split(',')))
        require(len(cfg)==7 and cfg not in grids)
        cutoff=int(re.search(r'theorem verified : Certified cfg (\d+) bands',text)[1])
        values=dict(re.findall(r'^def (m\d+) : List Nat := \[([0-9,]+)\]$',text,re.M))
        body=re.search(r'^def bands : List Band := \[(.+)?\]$',text,re.M)[1] or ''
        bands={}
        if body:
            for term in body.split(', '):
                w,key=re.fullmatch(r'⟨(\d+),(m\d+)⟩',term).groups()
                tags=list(map(int,values[key].split(',')))
                require(int(w)>=cutoff and tags==sorted(set(tags)))
                bands[int(w)]=tags
        grids[cfg]=(cutoff,bands)
    require(len(grids)==35)
    print('GRIDS',len(grids),'source digest',digest.hexdigest())
    return grids

@cache
def cells(mask,face):
    return frozenset((13+j//8,1+j%8) for j in range(16) if mask&(1<<(24*face+j)))

@cache
def allowed(a,u,v):
    return all((g,g-a-i) not in cells(v,1) for g,i in cells(u,0))

def masks(grids,size):
    leaves=triples=total=0
    lost=[0,0,0]
    for plans in product(list(product(range(2),range(4))),repeat=3):
        turns=sum(r for s,r in plans)
        pos=[(s+r+1)//2 for s,r in plans]
        if turns>3 or sum(pos)>3:
            continue
        need=87+turns+3*(3-sum(pos))
        caps=[]
        cfgs=[]
        for i,k in enumerate(size):
            j=(i+1)%3
            cfg=(k,size[i-1],size[j])
            cfgs.append(cfg+plans[i-1]+plans[j])
            possible=[t-1 for (v,a,b,x,l,y,r),(t,bs) in grids.items()
                      if (v,a,b)==cfg and x==y==0 and not bs
                      and l>=sum(plans[i-1]) and r>=sum(plans[j])]
            caps.append(min(possible))
        if sum(caps)<need:
            continue
        leaves+=1
        require(pos==[1,1,1])
        for i,cfg in enumerate(cfgs):
            cut,bands=grids[cfg]
            require(cut<=need-sum(caps)+caps[i] and max(bands)<=caps[i])
        for score in product(*(grids[cfg][1] for cfg in cfgs)):
            if sum(score)<need:
                continue
            triples+=1
            sets=[grids[cfg][1][v] for cfg,v in zip(cfgs,score)]
            count=prod(map(len,sets))
            total+=count
            good=0
            for i,j,k in product(*sets):
                edges=[allowed(size[2],i,j),allowed(size[0],j,k),allowed(size[1],k,i)]
                if all(edges):
                    good+=1
                if sum(edges)==2:
                    lost[edges.index(False)]+=1
            print('JOIN',size,plans,'scores',score,'masks',tuple(map(len,sets)),
                  'tested',count,'compatible',good)
            require(good==0)
    require((leaves,triples)==((7,10) if size==(8,9,9) else (1,1)))
    print('COVERAGE',size,'plans',leaves,'score triples',triples,'cartesian',total,
          'survivors if one arc dropped',lost)

if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('inputs',type=Path,nargs='+')
    opt=args.parse_args()
    first()
    second()
    grids=read_grids(opt.inputs)
    for size in [(8,9,9),(8,8,10)]:
        masks(grids,size)
    print('PASS arithmetic and terminal joins on supplied grids, no table coverage claim')
