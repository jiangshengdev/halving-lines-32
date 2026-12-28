"""Build a temporary bounded-literal writer from the pinned distribution.

The change only concerns output syntax. The source, proof objects, original
kernel replays, statement comparator and both checking kernels are unchanged.
"""
from hashlib import sha256
from pathlib import Path
import os
from subprocess import run, check_output
import sys

HERE = Path(__file__).resolve().parent
WRITER = '2e839d4ac1ef1992cfe09c489a97928ad8f8eaea3925bc76b511c6bf85e1b8aa'
TARGET = 'H32.halving_lines_32_exact'
# Built-ins, the target, allowed axioms and primitive targets of Lake.CLI.Check.
TARGETS = ('Quot Quot.mk Quot.lift Quot.ind ' + TARGET +
           ' propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow'
           ' Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor'
           ' Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce'
           ' Nat String String.mk Char optParam autoParam semiOutParam outParam').split()


def replace(src, before, after):
    if src.count(before) != 1:
        raise ValueError('Unexpected exporter source')
    return src.replace(before, after)


def build(dest):
    prefix = Path(check_output(['lean', '--print-prefix'], text=True).strip())
    basic = (prefix / 'src/lean/LeanExport/Basic.lean').read_bytes()
    if sha256(basic).hexdigest() != WRITER:
        raise ValueError('Use the official 4.37.0 Linux distribution')
    code = basic.decode()
    # Only the writer lives in this temporary namespace. Keep the upstream header.
    code = code.replace('namespace LeanExport', 'namespace CompactWriter')
    code = code.replace('end LeanExport', 'end CompactWriter')
    start = 'def removeMData (e : Expr) : M Expr := do'
    code = replace(code, start, (HERE / 'numerals.lean.inc').read_text() + '\n' + start)
    code = replace(code, '  | .bvar .. | .sort .. | .const .. | .lit _ => pure e',
                   '  | .lit (.natVal n) => pure (packedNat (← get).visitedExprs n)\n'
                   '  | .bvar .. | .sort .. | .const .. | .lit (.strVal _) => pure e')
    code = replace(code, '("name", "lean4export")', '("name", "lean4export-bounded")')
    code += """
public def main (args : List String) : IO Unit := do
  let mod :: targets := args | throw (IO.userError "missing module")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod.toName}] {} (trustLevel := 0)
  let names := [``Nat.add, ``Nat.shiftLeft] ++ targets.map String.toName
  CompactWriter.dumpEnv env (some names)
"""
    src = dest / 'Compact.lean'
    compiler = dest / 'Compact.c'
    binary = dest / 'compact'
    src.write_text('-- Modified temporarily for the bounded H32 export.\n' + code)
    run(['lean', '-j1', '-s65536', '-R', dest, '-c', compiler, src], check=True)
    run(['leanc', '-O3', compiler, '-o', binary], check=True)
    return binary


def write_export(dest, out, module):
    exe = build(dest)
    with (out / 'Challenge.jsonl').open('xb') as stream:
        run(['leanexport', 'Challenge', '--', *TARGETS], stdout=stream, check=True)
    with (out / 'Solution.jsonl').open('xb') as stream:
        run([exe, module, *TARGETS], stdout=stream, check=True)
    for name in ('Challenge', 'Solution'):
        print(name, (out / (name + '.jsonl')).stat().st_size, 'export bytes', flush=True)


if __name__ == '__main__':
    os.environ['LEAN_ABORT_ON_PANIC'] = '1'
    build(Path(sys.argv[1]).resolve())
