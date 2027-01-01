# The maximum number of halving lines on 32 points

**Version 3 · 1 January 2027** · [Jiang Sheng](https://orcid.org/0009-0006-4414-2264) (family name Jiang, given name Sheng)

[Author-compiled PDF, 20 pages](halving-lines.pdf) · [Source](halving-lines.tex) · [AMS template](amsart-template.tex) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

[Hexagon 2612.10754v3](https://hexagonmath.org/2612.10754v3) · [Stamped PDF](https://hexagonmath.org/pdf/2612.10754v3) · [Published source](https://hexagonmath.org/src/2612.10754v3)

Hexagon published version 3 on 1 January 2027. The PDF in this directory is the author compilation without the platform stamp. The paper has not undergone human peer review. The mathematical results and [MIT-licensed proof snapshot](https://github.com/jiangshengdev/halving-lines-32/tree/5e5b24360fdceff12190b96bad8b2d2a25629fcd) are unchanged. The software citation now links directly to the full proof commit. The original auxiliary script `audit.py` was used during preparation and was not bundled with the paper or the pinned repository. We could not verify a public copy. Section 10.2 describes the independent reproduction route, which does not require that script. The repository’s `upper/replay_audit.py` serves a different purpose.

For mathematical corrections or problems reproducing the proof, [open a GitHub issue](https://github.com/jiangshengdev/halving-lines-32/issues) or email [jiangshengdev@outlook.com](mailto:jiangshengdev@outlook.com). Include the paper version and section or the proof commit, command and diagnostic. Remove private details before posting.

## Previous version 2

[Hexagon 2612.10754v2](https://hexagonmath.org/2612.10754v2) · [Stamped PDF](https://hexagonmath.org/pdf/2612.10754v2) · [Submitted source](https://hexagonmath.org/src/2612.10754v2) · [Archived Git edition](https://github.com/jiangshengdev/halving-lines-32/tree/56ea674212d48de59449875b9e8f630aa98fda9e/preprint)

Hexagon published v2 on 29 December 2026. The archive preserves the earlier author compilation without the platform stamp. Cite version 3 and the exact proof revision separately.

## Historical version 1

The [Hexagon record](https://hexagonmath.org/2612.10754) retains
[2612.10754v1](https://hexagonmath.org/2612.10754v1).
The [official stamped v1 PDF](https://hexagonmath.org/pdf/2612.10754v1) and
[v1 source](https://hexagonmath.org/src/2612.10754v1) are available from Hexagon.
The [archived 21-page PDF](hexagon-v1/halving-lines.pdf) is the author's
compilation of the [submitted manuscript](hexagon-v1/halving-lines.tex). The files
preserve the original bytes of `main.tex` and `main.pdf` under descriptive
filenames. See also the [original repository snapshot](https://github.com/jiangshengdev/halving-lines-32/tree/51d026b5d5ed7536308384b29da3420c46717bf6/preprint).

## Check the Git revision and v1 archive

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| `halving-lines.tex` | 89,155 | `87dcd8a9c025ede9b47a7a12110d4329a0b1b109dc19d85232fcc725183bb1af` |
| `halving-lines.pdf` | 517,173 | `ecc55fb0bb4b71b58112f40ceac5df66dbe372b6427cd5735c69de1719bf37cb` |
| `amsart-template.tex` | 1,432 | `01e9e66f1938ee0d15c14d812e924a06d637930ae2eb2ca3241618faeb207f98` |
| `hexagon-v1/halving-lines.tex` | 89,968 | `42cfd4340075b661831ae9357b0e8dd3db7c4e5817fa4971b710848e6765964b` |
| `hexagon-v1/halving-lines.pdf` | 331,612 | `19e8e71f3ac3487bbb9a6500b55537dffdfc279df9f2f57863ab5c87214d6e17` |

From the repository root, check all files in this directory against
the [repository manifest](../SHA256SUMS).

```sh
grep '  preprint/' SHA256SUMS | sha256sum --check --strict
```

## Build the article

Use Bash, GNU coreutils, `cmp` and pdfLaTeX with the article's packages and
fonts. The source includes its TikZ figures, integer data and bibliography.
A full TeX Live installation suffices. The author used pdfTeX 1.40.26
(TeX Live 2025/dev/Debian).

```sh
./preprint/build.sh       # Git edition
./preprint/build.sh --v1  # archived author compilation
```

The script copies the source into a new directory under `TMPDIR` (default
`/tmp`), fixes the build date and runs pdfLaTeX three times with shell
escape disabled. It prints the path and SHA-256 of the rebuilt PDF, compares
it with the corresponding checked-in PDF and leaves the archived files untouched. Other TeX or
font versions may produce different bytes. This command only builds the paper.

## Formal proof

The paper cites the [frozen proof commit
`5e5b24360fdceff12190b96bad8b2d2a25629fcd`](https://github.com/jiangshengdev/halving-lines-32/tree/5e5b24360fdceff12190b96bad8b2d2a25629fcd).
The [successful verification run 52324171046](https://github.com/jiangshengdev/halving-lines-32/actions/runs/52324171046)
checked that commit, including both source replays and the two kernel
checks of one export. For proof reproduction, follow the
[instructions at that revision](https://github.com/jiangshengdev/halving-lines-32/blob/5e5b24360fdceff12190b96bad8b2d2a25629fcd/README.md#reproduce).
The manifest digest in the paper refers to that revision, before the
original five manuscript-directory entries were appended.

## Rights

The article, original figures and this README are licensed under
[CC BY 4.0](LICENSE). The build script and project software use the
[repository's MIT license](../LICENSE). [Third-party notices](../NOTICE.md)
continue to apply.
