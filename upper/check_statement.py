"""Compare H32's public type to H30 after only the three numerical changes."""
from hashlib import sha256
from pathlib import Path
import re

HERE=Path(__file__).resolve().parent

def statement(path,name):
    body=path.read_text()
    start='theorem '+name+' :'
    if body.count(start)!=1:
        raise ValueError('missing or duplicated theorem name '+name)
    return body.split(start)[1].split(':= by')[0].strip()

def compare():
    old=statement(Path('Sharp/Exact.lean'),'halving_lines_30_exact')
    new=statement(HERE/'lean/H32/Exact77.lean','halving_lines_32_exact')
    numbers={'30':'32','14':'15','70':'77'}
    expected=old
    for a,b in numbers.items():
        expected,count=re.subn(r'\b'+a+r'\b',b,expected)
        if count!=(2 if a=='14' else 1):
            raise ValueError('unexpected source occurrences of '+a)
    def normalize(s):
        return ' '.join(re.sub(r'\bls\b','lines',s).split())
    if normalize(expected)!=normalize(new):
        raise ValueError('the real-plane statement differs from the H30 template')
    print('PUBLIC TYPE',sha256(normalize(new).encode()).hexdigest(),
          'H30 with 30 to 32, both 14 to 15, 70 to 77, line set binder renamed',flush=True)
    return 'open scoped Classical\nexample : '+expected+' := H32.halving_lines_32_exact\n'

if __name__=='__main__':
    print(compare(),end='')
