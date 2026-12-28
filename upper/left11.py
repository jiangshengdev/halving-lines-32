"""Generate the W11 bound with asymmetric shifts (9,7).

Nine retained Lehmer digits suffice. The proposed bytes are checked on
every allowed transition by the same Sharp.W11Combine interface as in H30.
"""
from hashlib import sha256
from pathlib import Path
import argparse
import subprocess

def once(s,a,b):
    if s.count(a)!=1:
        raise ValueError(a)
    return s.replace(a,b)

def generate(out):
    src=Path('Sharp/Gen/w11.cpp').read_bytes()
    if sha256(src).hexdigest()!='884d16c9c94d85ba3a7aa8fbf78a6b9fb24b08f6be9d405585189f97ad639e68':
        raise ValueError('wrong w11.cpp')
    h,n,label=2,41,'Left11'
    cpp=once(src.decode(),'W11(3).run',f'W11({h}).run')
    cpp=once(cpp,'val>43',f'val!={n}')
    (out/'H32').mkdir(parents=True,exist_ok=True)
    (out/f'{label}.cpp').write_text(cpp)
    subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra','-Wpedantic',
                    out/f'{label}.cpp','-o',out/label],check=True)
    subprocess.run([out/label,'left',out/'H32'/label],check=True)
    schedule=list(range(9,18))+list(range(17,6,-1))
    head='namespace H30.Cert.'+label+'\nopen W11 H30.Finite\nset_option maxHeartbeats 0\nset_option maxRecDepth 65536\n'
    previous=None
    imports='public import Sharp.W11Combine\npublic import H28.Finite.DataLoader'
    uses=[]
    digest=sha256()
    modules=[]
    def emit(name,body):
        code='module\n\n'+imports+'\n\n@[expose] public section\n\n'+head+'\n'+body+'\nend H30.Cert.'+label+'\n'
        (out/'H32'/f'{name}.lean').write_text(code)
        print(sha256(code.encode()).hexdigest(),name+'.lean',flush=True)
        modules.append(name)
    for j in reversed(range(20)):
        g=14-schedule[j]
        if g<=0:
            uses.append(f'(c{previous}.idle (by decide))')
            continue
        lines=[]
        for r in range(11):
            path=f'{label}/{j}.{r}.dat'
            data=(out/'H32'/path).read_bytes()
            if len(data)!=3628800//h:
                raise ValueError(path)
            digest.update(data)
            old=f'x{previous}_{r}' if previous is not None else '0'
            lines.append(f'noncomputable def x{j}_{r} : Nat := readLE% "{path}"')
            lines.append(f'theorem e{j}_{r} : Priced {h} {g} x{j}_{r} {old} := checked (by decide +kernel)')
        old=f'p{previous}' if previous is not None else '[]'
        lines.append(f'noncomputable def p{j} : Plane := ['+', '.join(f'x{j}_{r}' for r in range(11))+']')
        lines.extend([f'theorem c{j} : Book {h} {g} p{j} {old} := by','  apply combine'])
        lines.extend(f'  · exact e{j}_{r}' for r in range(11))
        lines.extend(['  · decide +kernel',''])
        name=f'{label}Step{j}'
        emit(name,'\n'.join(lines))
        imports=f'public import H32.{name}\npublic import H28.Finite.DataLoader'
        uses.append(f'(c{j}.active (by decide))')
        previous=j
    lines=[f'theorem series : Series {h} (columns 11 9 7 none 0) p0 :=']
    lines.extend('  .cons '+use+' (' for use in reversed(uses))
    goal=f'Dry.WCap 11 9 7 {n}'
    lines.extend(['  .nil'+')'*len(uses),'',f'theorem bound : {goal} :=',
                  '  series.bound (by decide) (by decide +kernel)',''])
    emit(label,'\n'.join(lines))
    (out/(label+'.modules')).write_text('\n'.join(modules)+'\n')
    print(label,len(modules)-1,'priced columns, concatenated numerals',digest.hexdigest(),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('out',type=Path)
    args=parser.parse_args()
    generate(args.out)
