# The maximum number of halving lines on 32 points

**[Version 3 manuscript](preprint/halving-lines.pdf) · 1 January 2027** · [TeX and version history](preprint/README.md)

This repository revision updates publication information and preserves the mathematics and [proof snapshot](https://github.com/jiangshengdev/halving-lines-32/tree/5e5b24360fdceff12190b96bad8b2d2a25629fcd). The preferred citation identifies the [published Hexagon v3](https://hexagonmath.org/2612.10754v3).

For mathematical corrections or problems reproducing the proof, [open a GitHub issue](https://github.com/jiangshengdev/halving-lines-32/issues) or email [jiangshengdev@outlook.com](mailto:jiangshengdev@outlook.com). Include the paper version and section or the proof commit, command and diagnostic. Remove private details before posting.

[Hexagon preprint 2612.10754v3](https://hexagonmath.org/2612.10754v3) · [Official PDF](https://hexagonmath.org/pdf/2612.10754v3) · [Author-compiled v3 PDF](preprint/halving-lines.pdf) · [Source and version history](preprint/README.md)

Cite [Jiang Sheng](https://orcid.org/0009-0006-4414-2264) for the [CC BY 4.0 paper](preprint/LICENSE). For reproduction, cite the [MIT-licensed proof snapshot, version 1.0.0](https://github.com/jiangshengdev/halving-lines-32/tree/5e5b24360fdceff12190b96bad8b2d2a25629fcd) separately. See [third-party terms](NOTICE.md).

**The maximum is 77.** Choose 32 distinct points in the real plane with no three collinear. A halving line has exactly 15 points in each open half-plane. The other two points lie on the line. Equal lines count once, even when their equations differ.

[![Clean build and dual kernel verification](https://github.com/jiangshengdev/halving-lines-32/actions/workflows/verify-h32.yml/badge.svg?branch=main)](https://github.com/jiangshengdev/halving-lines-32/actions/workflows/verify-h32.yml)

The Lean theorem [`H32.halving_lines_32_exact`](upper/lean/H32/Exact77.lean#L28) uses `IsGreatest`. It proves both attainment and the upper bound for every admissible set. Its statement quantifies over finite sets of real coordinate pairs and affine zero sets with a nonzero normal. It includes vertical lines. It has no hypotheses about the hull, crossing number, a particular order type or a table of cases.

* **Attainment.** The [32 integer points](lower/Q77.txt) have 77 distinct halving lines. [Lean checks the witness](lower/lean/H32/Lower77.lean), including the embedding into the real plane. The [line catalogue](lower/affine77.tsv) lists the supporting pairs, primitive equations and side masks.
* **Upper bound.** A [geometric sweep](upper32/H32/Geometry.lean) converts each such set into an adjacent-swap reversal. Its halving lines correspond to exchanges at gate 16. [The word bound](upper/lean/H32/Exact77.lean#L13) rules out 78 such exchanges even in the larger combinatorial class.
* **Related statements.** [`H32.exact_pairs`, `H32.exact_words` and `H32.list_exact`](upper/lean/H32/Final77.lean) cover ordered pairs, abstract sweeps and length-496 lists. A [separate reversal word](word/W77.txt) attains 77. The proof of geometric attainment uses the coordinates directly.

Read the [proof guide](audit/guide.md), [theorem index](audit/h32/roots.tsv), [expanded types and axiom reports](audit/h32/exact-audit.txt) and [verification notes](audit/README.md).

Jiang Sheng directed this AI-generated work. The author has not independently verified the full proof. The paper has not undergone human peer review. See [contributions](CONTRIBUTIONS.md), [license](LICENSE), [third-party terms](NOTICE.md) and [citation metadata](CITATION.cff).

## Proof provenance

The [upper bound](upper/lean/H32/Exact77.lean#L13-L15) uses `H30.word_upper70` and `Cert.W10_10_7.bound`. The [shared file hashes](audit/h30/modules.sha256) and [dependency report](audit/h32/dependencies.txt) document the H30 inputs. They include [finite verification code and 18 binary price inputs inherited from H28](NOTICE.md#shared-proofs-and-certificates).

[Adam Henriksson’s configuration Q](lean/H30/HenrikssonQ.lean) is retained under CC BY 4.0 only for the 30-point regression checks. The [32-point witness](lower/Q77.txt) was constructed independently.

The [updated metadata](palomar/formalization.yaml) distinguishes these dependencies from the H30 certificate packaging reused in the [frozen H32 comparison](https://github.com/jiangshengdev/halving-lines-32/tree/0f0e27ee6f99abd99436362dc5868e723dd38384/palomar). Its `Solution` and `Challenge` modules belong to that snapshot.

## Reproduce

Use Linux x86-64, Bash, Git, GNU coreutils, Python 3.12 and a C++20 compiler. The quick checks are offline and require no Lean installation.

```sh
git clone https://github.com/jiangshengdev/halving-lines-32.git
cd halving-lines-32
git rev-parse HEAD
sha256sum SHA256SUMS
./verify.sh --quick
```

The quick checks compare the real-plane statement with the established 30-point template, check all source and certificate hashes committed here, verify the integer witness and word, and retest the arithmetic and terminal joins. They do not rebuild the large tables or check proofs in a kernel.

For a full run install the [official Lean 4.37.0 Linux release](https://github.com/leanprover/lean4/releases/tag/v4.37.0). The [CI installer](tools/install-lean.sh) records its archive checksum. Put the release's `bin` directory on `PATH`. Allow network access to the nine locked dependency repositories, several hours, and ample temporary disk space. A machine with at least 16 GiB of RAM and 25 GiB of free disk is recommended.

```sh
./verify.sh --source
```

This starts from a new temporary directory, builds the [pinned sources](lean/lake-manifest.json), regenerates the numerical certificates, compiles the proof, replays both theorem batches in empty Lean kernel environments, compares the exported main statement and runs Lean and con-ron on the same solution export. Use `SHARP_JOBS=1` to serialize the shared library build. The default is two workers. No local proof cache, Git LFS or external data service is required.

## Verification record

| Prior Lean 4.37.0 empty-environment replay | Theorem roots | Declarations | Axiom-free roots |
|---|---:|---:|---:|
| [Shared 30-point proof](audit/h30/exact-replay.txt) | 98 | 32,482 | 4 |
| [Combined 32-point proof](audit/h32/exact-replay.txt) | 190 | 41,055 | 9 |

The batches overlap. The [main theorem alone](audit/h32/dependencies.txt) reaches 40,771 declarations. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The checked-in reference outputs come from completed source-proof replays. Consult [GitHub Actions](https://github.com/jiangshengdev/halving-lines-32/actions/workflows/verify-h32.yml) for the separate clean-build and dual-kernel verdict for a particular commit. All three jobs must succeed.

Lean is pinned at `8ace68f13a4e75a6379035dc8cb6366221ca8c1d` and Mathlib at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. The shared library is taken from the [public 30-point release](https://github.com/jiangshengdev/halving-lines-30/tree/e1664c055436df976706a2aee1c1f8eaae580ddc). Its original Lake project name, module names and namespaces are retained for reproducibility. The top-level verification command includes the entire 32-point proof.
