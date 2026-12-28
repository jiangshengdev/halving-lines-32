"""Generate or verify the line and side masks for independent inspection of Q77."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
Q=ROOT/'lower/Q77.txt'
CATALOGUE=ROOT/'lower/affine77.tsv'
DIGEST='564da523ca898f22f1a06c76453bfcc765bd6e7740ee5770f32f929feafd72bc'

def require(ok,reason):
    if not ok:
        raise ValueError(reason)

def masks(P,A,B,C):
    plus=minus=zeros=0
    for t,(x,y) in enumerate(P):
        value=A*x+B*y+C
        if value>0:
            plus|=1<<t
        elif value<0:
            minus|=1<<t
        else:
            zeros|=1<<t
    return plus,minus,zeros

def catalogue(P):
    rows=['i\tj\tA\tB\tC\tpositive_hex\tnegative_hex']
    for i,j in combinations(range(len(P)),2):
        x,y=P[i]
        u,v=P[j]
        A,B,C=y-v,u-x,x*v-u*y
        g=gcd(A,B,C)
        if A<0 or (A==0 and B<0):
            g=-g
        A,B,C=A//g,B//g,C//g
        r,l,z=masks(P,A,B,C)
        require(z==((1<<i)|(1<<j)),'collinearity or wrong endpoints')
        if r.bit_count()==l.bit_count()==15:
            rows.append(f'{i+1}\t{j+1}\t{A}\t{B}\t{C}\t{r:08x}\t{l:08x}')
    return ('\n'.join(rows)+'\n').encode()

def verify(P,text):
    # Read the normal triples, independently of the construction loop.
    pairs=set()
    lines=set()
    for row in text.decode().splitlines()[1:]:
        s,t,a,b,c,positive,negative=row.split('\t')
        i,j,A,B,C=map(int,(s,t,a,b,c))
        require(1<=i<j<=32,'wrong endpoints')
        require((A,B)>(0,0) and gcd(A,B,C)==1,'non-primitive normal or wrong sign')
        r,l,z=masks(P,A,B,C)
        require(r==int(positive,16) and l==int(negative,16),'wrong side mask')
        require(r.bit_count()==l.bit_count()==15,'wrong counts')
        require(z==((1<<(i-1))|(1<<(j-1))),'wrong support')
        pairs.add((i,j))
        lines.add((A,B,C))
    require(len(lines)==len(pairs)==len(text.decode().splitlines())-1==77,'wrong cardinality')

if __name__=='__main__':
    args=ArgumentParser()
    args.add_argument('--emit',action='store_true')
    opt=args.parse_args()
    data=Q.read_bytes()
    require(sha256(data).hexdigest()==DIGEST,'changed witness')
    pts=[tuple(map(int,r.split())) for r in data.decode().splitlines()]
    require(len(set(pts))==len(pts)==32,'wrong point count')
    result=catalogue(pts)
    verify(pts,result)
    if opt.emit:
        sys.stdout.buffer.write(result)
    else:
        require(CATALOGUE.read_bytes()==result,'catalogue bytes differ')
        print('Q77',DIGEST)
        print('affine77.tsv',sha256(result).hexdigest())
        print('PASS 496 supporting pairs checked, 77 distinct primitive triples, each with 15 positive, 15 negative and 2 zero')
