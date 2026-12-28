"""Numerals and proof obligations for the two 11-label mask bounds.

From the 4.37 port lean directory, supply a new output directory under
.lake. The C++ program proposes numbers only. Each compiled module proves
every corresponding suffix inequality using the public W11 interface.
"""
from hashlib import sha256
from pathlib import Path
import argparse
import subprocess

def once(s,a,b):
    if s.count(a)!=1:
        raise ValueError(a)
    return s.replace(a,b)

def generate(out,cut):
    src=Path('Sharp/Gen/w11.cpp').read_bytes()
    if sha256(src).hexdigest()!='884d16c9c94d85ba3a7aa8fbf78a6b9fb24b08f6be9d405585189f97ad639e68':
        raise ValueError('wrong w11.cpp')
    cpp=once(src.decode(),'cut != 2 && cut != 3','cut < 1 || cut > 3')
    h=2 if cut else 1
    n=40 if cut else 41
    label='Ban11' if cut else 'Full11'
    # There are ten columns on each face. Absent centers need no credit.
    if cut:
        cpp=once(cpp,'int goal = 14-shift;', '''int goal = 14-shift;
        if (goal==3 || goal==5 || (id<10 && goal==4)) return;''')
    cpp=once(cpp,'W11(2).run',f'W11({h}).run')
    cpp=once(cpp,'val>43',f'val!={n}')
    (out/'H32').mkdir(parents=True,exist_ok=True)
    (out/f'{label}.cpp').write_text(cpp)
    subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra','-Wpedantic',
                    out/f'{label}.cpp','-o',out/label],check=True)
    subprocess.run([out/label,'mid',out/'H32'/label],check=True)
    schedule=list(range(8,18))+list(range(17,7,-1))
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
        if g<=0 or (cut and (g in (3,5) or (j<10 and g==4))):
            uses.append(f'(c{previous}.idle78 (by decide))' if cut else f'(c{previous}.idle (by decide))')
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
        uses.append(f'(c{j}.active78 (by decide))' if cut else f'(c{j}.active (by decide))')
        previous=j
    if cut:
        imports+='\npublic import H32.Eleven78'
    lines=[f'theorem series : {"Series78" if cut else "Series"} {h} (columns 11 8 8 none 0) p0 :=']
    lines.extend('  .cons '+use+' (' for use in reversed(uses))
    goal='BanCap78' if cut else f'Dry.WCap 11 8 8 {n}'
    lines.extend(['  .nil'+')'*len(uses),'',f'theorem bound : {goal} :=',
                  '  series.bound (by decide) (by decide +kernel)',''])
    emit(label,'\n'.join(lines))
    (out/(label+'.modules')).write_text('\n'.join(modules)+'\n')
    print(label,len(modules)-1,'priced columns, concatenated numerals',digest.hexdigest(),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('out',type=Path)
    parser.add_argument('--cut',action='store_true')
    args=parser.parse_args()
    generate(args.out,args.cut)
