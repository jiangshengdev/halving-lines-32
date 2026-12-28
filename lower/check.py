"""Exact tests of rational planar point sets; input is one x y pair per line."""
from fractions import Fraction
from itertools import combinations
from math import gcd,lcm
from pathlib import Path
from hashlib import sha256
import sys

def read(filename):
    data = Path(filename).read_bytes()
    rows=[tuple(map(Fraction,row.split())) for row in data.decode().splitlines() if row.strip()]
    den=lcm(*(z.denominator for row in rows for z in row))
    pts=[(int(x*den),int(y*den)) for x,y in rows]
    print('input',Path(filename).name,sha256(data).hexdigest(),'integer scale',den)
    return pts

def check(P):
    n=len(P)
    if n!=32 or len(set(P))!=n: raise ValueError('need 32 distinct points')
    def area(i,j,k):
        x,y=P[i]
        return (P[j][0]-x)*(P[k][1]-y)-(P[k][0]-x)*(P[j][1]-y)
    triples=[(abs(area(i,j,k)),i+1,j+1,k+1) for i,j,k in combinations(range(n),3)]
    smallest=min(triples)[0]
    where=[(i,j,k) for value,i,j,k in triples if value==smallest]
    print('triples',len(triples),'minimum absolute determinant',smallest,'at (one-based)',*where)
    if not smallest:raise ValueError('collinearity')
    lines=set()
    edges=[]
    degree=[0]*n
    hist=[0]*16
    for i,j in combinations(range(n),2):
        a=P[i][1]-P[j][1]
        b=P[j][0]-P[i][0]
        c=-a*P[i][0]-b*P[i][1]
        g=gcd(a,b) * (1 if (a,b)>(0,0) else -1)
        lines.add((a//g,b//g,c//g))
        signs=[a*x+b*y+c for x,y in P]
        if signs!=[area(i,j,k) for k in range(n)]:raise ValueError('determinant/line mismatch')
        l=sum(v>0 for v in signs)
        r=sum(v<0 for v in signs)
        if l+r!=30: raise ValueError('degenerate line')
        hist[min(l,r)]+=1
        if l==r==15:
            edges.append((i+1,j+1))
            degree[i]+=1
            degree[j]+=1
    if len(lines)!=496 or not all(d%2 for d in degree): raise ValueError('incidence check')
    print('distinct lines',len(lines),'histogram',hist)
    print('degree',degree)
    print('halving pairs (one-based)',*edges)
    print('halving lines',len(edges))
    return len(edges)

if __name__=='__main__':
    actual=check(read(sys.argv[1]))
    if len(sys.argv)>2 and actual!=int(sys.argv[2]): raise SystemExit('wrong count')
