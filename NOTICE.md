# Rights and third-party notices

The [MIT License](LICENSE), Copyright (c) 2026 Jiang Sheng, applies to the project software, Lean formalization, original documentation and computational certificates to the extent Jiang Sheng holds rights in them. The material identified below retains its original terms.

## Shared proofs and certificates

The [public H30 release](https://github.com/jiangshengdev/halving-lines-30/tree/e1664c055436df976706a2aee1c1f8eaae580ddc) supplies the [shared input files](audit/h30/modules.sha256), including its 30-point theorem and verification tools, the two word conversions and two numeric data files. We retain its [MIT notice](https://github.com/jiangshengdev/halving-lines-30/blob/e1664c055436df976706a2aee1c1f8eaae580ddc/LICENSE) in [LICENSE](LICENSE). The H30 verification procedure and geometry have been adapted to the 32-point proof. The small tag list in [p10-9-8.txt](supplement/data/p10-9-8.txt) records the 44 score-35 masks also present in [DryData](lean/Sharp/DryData.lean).

The shared work adapts [H28](https://github.com/jiangshengdev/halving-lines-28/tree/0142fc7493bbbba475e6475d66f8d9d518290e05), including the kernel replay program, finite verification code and 18 binary price inputs. That snapshot's [MIT grant for code and computational certificates](https://github.com/jiangshengdev/halving-lines-28/blob/0142fc7493bbbba475e6475d66f8d9d518290e05/CONTRIBUTIONS.md#reuse) and [license notice](https://github.com/jiangshengdev/halving-lines-28/blob/0142fc7493bbbba475e6475d66f8d9d518290e05/LICENSE) are preserved. No manuscript is included.

## Creative Commons material in the 30-point batch

Adam Henriksson, [A Counterexample to the Halving-Line Conjecture for Straight-Line Crossing Minimizers](https://hexagonmath.org/2612.07622v1), version 1, 25 December 2026, Appendix A, configuration Q. That construction remains under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/) and is excluded from the MIT grant. [HenrikssonQ.lean](lean/H30/HenrikssonQ.lean) transcribes its integer coordinates as Lean pairs in the original row order, without numerical changes. It is retained for the complete 30-point regression replay. No endorsement is implied.

The [32-point configuration](lower/Q77.txt) was constructed independently in this project. See [its derivation and checks](lower/README.md).

## Toolchain and dependencies

The official [Lean 4.37.0 distribution](https://github.com/leanprover/lean4/releases/tag/v4.37.0) and the [locked packages](lean/lake-manifest.json) are obtained separately. See [upstream licenses and hashes](audit/dependencies.md). Lean includes its own LICENSE and LICENSES files.

For export, [the build script](tools/export.py) creates a temporary adapted copy of Lean's [LeanExport/Basic.lean](https://github.com/leanprover/lean4/blob/8ace68f13a4e75a6379035dc8cb6366221ca8c1d/src/LeanExport/Basic.lean), Copyright (c) 2025 Lean FRO, LLC, by Henrik Böving, under [Apache-2.0](https://github.com/leanprover/lean4/blob/8ace68f13a4e75a6379035dc8cb6366221ca8c1d/LICENSE). It retains the original header, marks the adaptation, changes the writer namespace and represents large naturals as bounded literals joined by addition and binary shifts. Neither the writer nor a modified Lean distribution is vendored here. Temporary export bundles carry the project and dependency notices.
