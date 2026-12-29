from pathlib import Path
import json,sys,tomllib
from scripts.submission_contract import load_formalization_metadata
from scripts.source_requirements import inspect_lean_sources
from scripts.verify_submission import load_comparator_config
evidence,issues=inspect_lean_sources(Path("."))
assert not issues,issues
print(evidence)
p=Path('palomar')
ref=Path('upper/lean/H32/Exact77.lean').read_text().split('theorem halving_lines_32_exact :')[1].split(' := by')[0]
for name,body in [('Challenge','sorry'),('Solution','exact H32.halving_lines_32_exact')]:
 s=(p/(name+'.lean')).read_text()
 assert s.split('theorem PalomarH32.maximum :')[1]==ref+' := by\n  '+body+'\n'
 if name=='Challenge': assert 'import H32' not in s
 else: assert 'import Challenge' not in s
assert load_comparator_config(p/'comparator.json')==dict(challenge_module='Challenge',solution_module='Solution',theorem_names=['PalomarH32.maximum'],permitted_axioms=['propext','Quot.sound','Classical.choice'])
load_formalization_metadata(p/'formalization.yaml')
print('PASS exact statement, isolation, comparator and official metadata')
assert (p/'lake-manifest.json').read_bytes()==Path('lean/lake-manifest.json').read_bytes()
assert (p/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.0'
cfg=tomllib.loads((p/'lakefile.toml').read_text())
assert cfg['require'][0]['rev']=='b19a33db3379b26e9dd8e640ee93c4f0548fca0a'
assert cfg['defaultTargets']==['Challenge','Solution']
for l in cfg['lean_lib']:
 for m in l.get('roots',[]): assert (p/(m.replace('.','/')+'.lean')).exists(),m
print('PASS pins and Lake roots')
for d,n in [('Sharp',38),('H32',67)]:
 assert len(list((p/d/'Pages').glob('*.bin' if d=='Sharp' else '*.lz4')))==n,d+' page dictionaries incomplete'
