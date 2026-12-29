#!/usr/bin/env bash
set -euo pipefail
cd palomar
work=$(mktemp -d)
export LEAN_PATH="$work"
lean -o "$work/DictionaryBlock.olean" DictionaryBlock.lean
lean -o "$work/PageReader.olean" PageReader.lean
lean -o "$work/DataLoader.olean" H28/Finite/DataLoader.lean
cat DictionaryBlock.lean > "$work/Test.lean"
cat >>"$work/Test.lean" <<'LEAN'

def main (args : List String) : IO Unit := do
  for arg in args do
    let raw ← DictionaryBlock.unpack (← IO.FS.readBinFile arg)
    IO.FS.writeBinFile (arg ++ ".decoded") raw
LEAN
(
  cd "$work"
  lean -c Test.c Test.lean
  leanc -O2 -o decode Test.c
)
mkdir "$work/samples"
cp H32/Pages/*.lz4 "$work/samples/"
/usr/bin/time -v "$work/decode" "$work"/samples/*.lz4
jq -r '.streams | to_entries[] | "\(.value.packed_sha256)  \(.key).lz4.decoded"' pages.json > "$work/expected"
(cd "$work/samples" && sha256sum --check --strict --quiet "$work/expected")
echo 'Lean decoded all 67 dictionaries with matching hashes'
