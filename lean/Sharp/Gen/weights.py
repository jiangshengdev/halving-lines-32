"""Emit numeric suffix potentials and Lean kernel obligations. No trusted numerical output."""
from pathlib import Path
from hashlib import sha256
import argparse
import subprocess

HERE = Path(__file__).resolve().parents[2]
GEN = HERE / 'Sharp' / 'Gen'
WORK = HERE / '.lake' / 'price'

def prepare():
    WORK.mkdir(parents=True,exist_ok=True)
    subprocess.run(['c++','-std=c++17','-O3','-Wall','-Wextra','-Wpedantic',
                    GEN/'price.cpp','-o',WORK/'price'],check=True)

def generate(k,a,b,w,ban=False,source=True):
    name = ('B' if ban else 'W')+f'{k}_{a}_{b}'
    out = WORK / name
    result = subprocess.check_output([WORK/'price',str(k),str(a),str(b),str(int(ban)),out],text=True)
    if int(result)!=w:
        raise RuntimeError((name,w,result))
    print(name,w,flush=True)
    raw = ['import Sharp.Dense','import Sharp.DryData','import H28.Finite.DataLoader','',
           '/-! Every proposed price is read as a natural number literal. The guarded',
           'inequalities below are evaluated by the Lean kernel. -/',
           f'namespace H30.Cert.{name}','open H30.Finite','set_option maxHeartbeats 0',
           'set_option maxRecDepth 65536','']
    cols = [('false',i) for i in range(a,18)] + [('true',i) for i in range(17,b-1,-1)]
    keys = {sha256(bytes((out/'0.bin').stat().st_size)).digest():'0'}
    literals = []
    for j in reversed(range(len(cols))):
        data = out / f'{j}.bin'
        h = sha256(data.read_bytes()).digest()
        if h not in keys:
            v = f'readLE% "../.lake/price/{name}/{j}.bin"'
            keys[h] = 'p'+str(j)
        else:
            v = keys[h]
        literals.append(f'noncomputable def p{j} : Price := {v}')
    raw.extend(literals)
    raw.append(f'noncomputable def p{len(cols)} : Price := 0')
    raw.append('')
    flag = str(ban).lower()
    for j,(sec,i) in enumerate(cols):
        raw.extend([f'def c{j} : Col := ⟨{sec},{i},{k},0⟩',
            f'theorem d{j} : dense {k} c{j} p{j} p{j+1} {flag} = true := by decide +kernel'])
    raw.extend(['',f'theorem tables : Tables {k} {flag} (columns {k} {a} {b} none 0) p0 :=',
        '  '+''.join(f'.cons d{j} (' for j in range(len(cols)))+'.nil'+')'*len(cols),
        '',f'theorem bound : '+('Dry.BannedCap' if ban else f'Dry.WCap {k} {a} {b} {w}')+' := by',
        ('  intro hs path allowed' if ban else '  intro hs path'),
        '  have h := tables.bound (by decide) path '+('(good_ban allowed)' if ban else '(good_plain hs)'),
        '  exact h.trans (by decide +kernel)','',f'end H30.Cert.{name}',''])
    if source:
        (HERE/'Sharp'/(name+'.lean')).write_text('\n'.join(raw))

def weights():
    for line in (HERE.parent/'supplement'/'data'/'maxW.txt').read_text().splitlines():
        k,u,v,_,w=line.split()
        yield int(k),14-int(u),14-int(v),int(w),False
    yield 9,8,10,29,False
    yield 9,9,9,27,True

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('modules',nargs='+')
    parser.add_argument('--data-only',action='store_true')
    args=parser.parse_args()
    prepare()
    todo=set(args.modules)
    for k,a,b,w,ban in weights():
        name=('B' if ban else 'W')+f'{k}_{a}_{b}'
        if name in todo:
            generate(k,a,b,w,ban,not args.data_only)
            todo.remove(name)
    if todo:
        raise RuntimeError(todo)
