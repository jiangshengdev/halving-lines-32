"""Check the printed kernel receipt in addition to the driver's exit status."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import re

START=re.compile(r'Kernel replay from an empty environment, ([1-9][0-9]*) declarations')
VERIFIED=re.compile(r'verified (\S+)  axioms #\[([^\]]*)\]')
ALLOWED={'propext','Classical.choice','Quot.sound'}

def audit(text,roots):
    if len(roots)!=len(set(roots)) or not roots:
        raise ValueError('duplicate or missing roots')
    lines=text.splitlines()
    for line in lines:
        if ' depends on axioms: [' in line:
            deps=line.split(' depends on axioms: [')[1].removesuffix(']')
            if set(deps.split(', '))-ALLOWED:
                raise ValueError('unexpected printed axiom list')
    heads=[s for s in lines if s.startswith('Kernel replay ')]
    if len(heads)!=1 or not (header:=START.fullmatch(heads[0])):
        raise ValueError('missing or duplicated kernel header')
    index=lines.index(heads[0])
    if [s for s in lines if s.startswith('verified ')]!=lines[index+1:index+1+len(roots)]:
        raise ValueError('unexpected lines in replay')
    evidence=lines[index:index+len(roots)+1]
    if len(evidence)!=len(roots)+1:
        raise ValueError('truncated replay')
    union=set()
    for line,name in zip(evidence[1:],roots,strict=True):
        match=VERIFIED.fullmatch(line)
        if not match or match[1]!=name:
            raise ValueError('unexpected root or malformed axiom list for '+name)
        axioms=[] if not match[2] else match[2].split(', ')
        if set(axioms)-ALLOWED or len(axioms)!=len(set(axioms)):
            raise ValueError('unexpected or repeated axiom for '+name)
        union.update(axioms)
    key=sha256(('\n'.join(evidence)+'\n').encode()).hexdigest()
    return len(roots),int(header[1]),sorted(union),key

if __name__=='__main__':
    args=ArgumentParser()
    args.add_argument('spec',type=Path)
    args.add_argument('log',type=Path)
    opt=args.parse_args()
    module,*roots=opt.spec.read_text().split()
    text=opt.log.read_text()
    n,count,axs,key=audit(text,roots)
    print('KERNEL RECEIPT',module,n,'roots',count,'declarations',axs,key)
