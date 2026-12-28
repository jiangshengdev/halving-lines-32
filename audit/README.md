# How the checks fit together

Use the [top-level verifier](../verify.sh). Plain `lake build` reaches only part of the reused library. The working directory is new on every full run. It is populated exclusively from files in [SHA256SUMS](../SHA256SUMS). The checksum file does not hash itself. Pin the Git commit or record `sha256sum SHA256SUMS` independently.

## Offline checks

`./verify.sh --quick` checks the release manifest, pinned versions, source import graph, [root locations](h32/roots.tsv), reference outputs and the real-plane statement. Six negative controls per batch must reject altered axioms, dropped, duplicated or reordered roots and concatenated receipts. It checks the [integer data](../lower/README.md) and [terminal joins](../upper/check-bridge.py) separately. It uses the committed generated source files and verifies the declared page counts. Numerical page contents are regenerated and checked during the source build.

## Clean source build

1. Fetch each of the [nine locked Git revisions](../lean/lake-manifest.json) and build the necessary Lean modules from source. Verify the revisions and tracked files before and after the build.
2. Run the shared [`sharp.py exact`](../lean/sharp.py) on 177 Sharp modules. Check all source and input records, 98 printed theorem types and axiom lists, and the complete empty-environment replay.
3. Generate 70 H32 modules in an empty directory. Compare each one byte for byte with [the committed copy](../certificates/H32), and check every ordered page stream. Reconstruct [the sparse ten-label proof](../upper/ten78.py) as an additional check. Compile the 162 H32 and model modules in dependency order against the freshly checked library.
4. Require a Lean example with the H30 public type after replacing 30 with 32, each 14 with 15, and 70 with 77. [The textual comparison](../upper/check_statement.py) permits whitespace and the local name of the line set to differ. Reproduce all 190 printed types and axiom lists. Traverse [the main theorem alone](../upper/Dependency32.lean) and check 60 required or excluded dependencies.
5. [Replay](../lean/Replay.lean) the full combined closure, starting with an empty Lean kernel environment at trust level zero. The procedure imports compiled declarations as data, includes inductive blocks, replays every group, verifies presence of every declaration and requires every root to be a theorem. Both batches reject unsafe or partial dependencies and all axioms outside `propext`, `Classical.choice` and `Quot.sound`.

| Batch | Types and axioms | Empty-kernel receipt | Numerical inputs |
|---|---|---|---|
| H30 | [98 roots](h30/exact-audit.txt) | [32,482 declarations](h30/exact-replay.txt) | [38 streams, 1,902 pages, 3,123,400,320 bytes](h30/generated.txt) |
| H32 | [190 roots](h32/exact-audit.txt) | [41,055 declarations](h32/exact-replay.txt) | [67 streams, 1,633 pages, 1,630,258,560 bytes](h32/generated.txt) |

In each `generated.txt` file, `SOURCE` gives the SHA-256 of a Lean module. An `INPUT` record gives the module, number of reads, total byte length and SHA-256 of the concatenation of length-prefixed pages in source order. Each length is an eight-byte unsigned little-endian integer. The shared [H30 manifest](h30/modules.sha256) covers the 268 library inputs, two model conversions and two data files inherited from the public release. The [H32 manifest](h32/modules.sha256) covers 88 project modules, four model files including the two conversions, and 70 generated modules.

The reference outputs are extracted theorem, dependency and kernel records from prior successful Lean 4.37.0 checks. They supply no premises to the proofs. Fresh replays must reproduce every header, ordered root and axiom array. The generator programs supply numerical proposals. Lean checks the inequalities used to justify the bounds.

## Independent export checks

After both source replays, the verifier exports the closure of `H32.halving_lines_32_exact` with the primitive targets and permitted axioms required by the Lean 4.37 Lake comparator. The auxiliary roots of the 190-root audit are not all needed by this theorem.

Decimal conversion of multi-megabyte natural number literals would make a direct export costly. The [writer](../tools/export.py) checks the SHA-256 of the official Lean export source and creates a temporary copy. In the export only, it represents large naturals by [balanced expressions](../tools/numerals.lean.inc) built from `Nat.add`, `Nat.shiftLeft` and literals of at most 720 bytes. Each split tests `low + (high <<< shift) = original` with integer arithmetic. Equal subexpressions share indices. The original Lean proofs, the two empty-kernel replays and the checking kernels are unchanged. This writer is outside the trusted proof. The exported proof must pass the following checks on its own.

* A separate temporary `Challenge` module imports only Mathlib's basic real and finite-set results and states the transformed H30 problem. Its single deliberate placeholder is used solely to export a comparison type. It is generated after the proofs have been checked and is never imported into the solution. The [comparison](../tools/Compare.lean) uses Lake's `compareAt` and `checkAxioms`, checks primitive definitions and rejects any additional solution axiom.
* The official `leanchecker --from-export` replays the solution file. Independently, `con-ron --verified` checks that same file. Both tools are bundled in the pinned Linux release. The two external jobs use a single sealed archive, verify the source manifest binding and print the SHA-256 of `Solution.jsonl`. This is an additional check of the exported real-plane result. It is separate from the two original source-proof replays.

Run all stages with `./verify.sh --source`. To retain the export for separate runs, specify a new directory.

```sh
work=$(mktemp -d)
./verify.sh --export "$work/export"
./verify.sh --kernel lean "$work/export"
./verify.sh --kernel con-ron "$work/export"
```

The [workflow](../.github/workflows/verify-h32.yml) uses standard public Linux runners. The archive is retained for one day for transfer between jobs. The `--export` command alone gives no verdict for the export kernels. A full pass requires a successful source job and both successful kernel jobs on the same commit. Read the [mathematical guide](guide.md) to review the relation between the formal statement and the geometric problem.
