#!/usr/bin/env bash
# SPDX-License-Identifier: MIT
set -euo pipefail

src=$(cd -- "$(dirname -- "$0")" && pwd -P)
out=$(mktemp -d "${TMPDIR:-/tmp}/halving-lines-32.XXXXXXXX")
printf 'Build directory: %s\n' "$out"
cp -- "$src/halving-lines.tex" "$out/main.tex"
cd -- "$out"

# Midnight UTC on the date of the submitted manuscript, 29 December 2026.
export TZ=UTC LC_ALL=C SOURCE_DATE_EPOCH=1798502400 FORCE_SOURCE_DATE=1
for pass in 1 2 3; do
    if ! pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
        main.tex >"pass-$pass.log" 2>&1; then
        tail -n 40 "pass-$pass.log" >&2
        exit 1
    fi
done

sha256sum main.pdf
if cmp -s main.pdf "$src/halving-lines.pdf"; then
    printf 'The rebuilt PDF matches the archived PDF byte for byte.\n'
else
    printf 'The PDF differs from the archive. Check the TeX distribution, packages and fonts.\n' >&2
fi
printf 'Rebuilt PDF: %s/main.pdf\n' "$PWD"
