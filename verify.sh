#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --check --strict --quiet SHA256SUMS
exec env -u CI python3 -I -B -S -u tools/verify.py "$@"
