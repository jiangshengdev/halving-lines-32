#!/usr/bin/env bash
# Install only into the ephemeral runner's temporary directory.
set -euo pipefail
test "$(git rev-parse HEAD)" = "$GITHUB_SHA"
git rev-parse HEAD HEAD^{tree}
sha256sum SHA256SUMS
sha256sum --check --strict --quiet SHA256SUMS
archive="$RUNNER_TEMP/lean-4.37.0-linux.tar.zst"
key=7b808df6098591a7f3ce1d473e7a6d55043683fc9fb35242db744ce871f25a43
curl --fail --silent --show-error --location --retry 3 --proto '=https' \
  https://github.com/leanprover/lean4/releases/download/v4.37.0/lean-4.37.0-linux.tar.zst -o "$archive"
echo "$key  $archive" | sha256sum --check --strict
tar --zstd -xf "$archive" -C "$RUNNER_TEMP"
rm -- "$archive"
echo "$RUNNER_TEMP/lean-4.37.0-linux/bin" >> "$GITHUB_PATH"
"$RUNNER_TEMP/lean-4.37.0-linux/bin/lean" --version
df -h "$RUNNER_TEMP"
free -h
nproc
