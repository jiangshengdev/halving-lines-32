# The maximum number of halving lines on 32 points

**Jiang Sheng · 29 December 2026**

Hexagon has published [2612.10754v1](https://hexagonmath.org/2612.10754).
The [official stamped PDF](https://hexagonmath.org/pdf/2612.10754v1) and
[v1 source](https://hexagonmath.org/src/2612.10754v1) are available from Hexagon.
The [21-page PDF in this directory](halving-lines.pdf) is the author's
compilation of the [submitted manuscript](halving-lines.tex). The files
preserve the original bytes of `main.tex` and `main.pdf` under descriptive
filenames.

## Check the archived files

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| `halving-lines.tex` | 89,968 | `42cfd4340075b661831ae9357b0e8dd3db7c4e5817fa4971b710848e6765964b` |
| `halving-lines.pdf` | 331,612 | `19e8e71f3ac3487bbb9a6500b55537dffdfc279df9f2f57863ab5c87214d6e17` |

From the repository root, check all five files in this directory against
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
./preprint/build.sh
```

The script copies the source into a new directory under `TMPDIR` (default
`/tmp`), fixes the build date and runs pdfLaTeX three times with shell
escape disabled. It prints the path and SHA-256 of the rebuilt PDF, compares
it with the archive and leaves the archived files untouched. Other TeX or
font versions may produce different bytes. This command only builds the paper.

## Formal proof

The paper cites the [frozen proof commit
`5e5b24360fdceff12190b96bad8b2d2a25629fcd`](https://github.com/jiangshengdev/halving-lines-32/tree/5e5b24360fdceff12190b96bad8b2d2a25629fcd).
The [successful verification run 52324171046](https://github.com/jiangshengdev/halving-lines-32/actions/runs/52324171046)
checked that commit, including both source replays and the two kernel
checks of one export. For proof reproduction, follow the
[instructions at that revision](https://github.com/jiangshengdev/halving-lines-32/blob/5e5b24360fdceff12190b96bad8b2d2a25629fcd/README.md#reproduce).
The manifest digest in the paper refers to that revision, before the
five manuscript-directory entries were appended.

## Rights

The article, original figures and this README are licensed under
[CC BY 4.0](LICENSE). The build script and project software use the
[repository's MIT license](../LICENSE). [Third-party notices](../NOTICE.md)
continue to apply.
