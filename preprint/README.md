# The maximum number of halving lines on 32 points

**[Jiang Sheng](https://orcid.org/0009-0006-4414-2264) · 29 December 2026**

[Read the 19-page Git edition](halving-lines.pdf) · [LaTeX source](halving-lines.tex) · [Reusable AMS template](amsart-template.tex)

Hexagon published [2612.10754v2](https://hexagonmath.org/2612.10754v2) on 29 December 2026.
Use the [official stamped v2 PDF](https://hexagonmath.org/pdf/2612.10754v2) or
[Hexagon v2 source](https://hexagonmath.org/src/2612.10754v2) for the published version.
The 19-page PDF here is the author's compilation without the platform stamp.
The revised layout preserves the
mathematical text, figures' data, references, byline, disclosures and license.
The Git edition adapts the [H28 template](https://github.com/jiangshengdev/halving-lines-28/blob/90fa9aebb06d2fc2a28ffa7c8faeac55b18b3956/preprint/amsart-template.tex)
with 11 pt AMS typography, A4 paper, one-inch margins, monochrome figures
and centered page numbers. A 24 pt footer offset adds about 4.22 mm of
space above each page number without moving the body text.
Subsection numbers remain visible because the
article cites them.

## Historical version 1

The [Hexagon record](https://hexagonmath.org/2612.10754) retains
[2612.10754v1](https://hexagonmath.org/2612.10754v1).
The [official stamped v1 PDF](https://hexagonmath.org/pdf/2612.10754v1) and
[v1 source](https://hexagonmath.org/src/2612.10754v1) are available from Hexagon.
The [archived 21-page PDF](hexagon-v1/halving-lines.pdf) is the author's
compilation of the [submitted manuscript](hexagon-v1/halving-lines.tex). The files
preserve the original bytes of `main.tex` and `main.pdf` under descriptive
filenames. See also the [original repository snapshot](https://github.com/jiangshengdev/halving-lines-32/tree/51d026b5d5ed7536308384b29da3420c46717bf6/preprint).

## Check both editions

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| `halving-lines.tex` | 88,448 | `3bbeb6456bbefacf7415b87eb59ba2838707d082e30196a8287f364dc38f146d` |
| `halving-lines.pdf` | 513,100 | `34b5726b0f4f11aecab71e4d0662ba8e2fc35b218dae520b30137e5e892133a4` |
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
