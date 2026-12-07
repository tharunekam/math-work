#!/usr/bin/env bash
set -euo pipefail

test "$(uname -m)" = x86_64
mkdir -p evidence
if ! brew list --versions coreutils >/dev/null; then brew install coreutils; fi
if ! command -v zstd >/dev/null; then brew install zstd; fi
gnu="$(brew --prefix coreutils)/libexec/gnubin"
"$gnu/timeout" --version
archive="$RUNNER_TEMP/lean-4.33.1-darwin.tar.zst"
curl --fail --location --retry 4 --output "$archive" https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-darwin.tar.zst
printf '%s  %s\n' "$LEAN_ARCHIVE" "$archive" | shasum -a 256 -c -
zstd -dq -c "$archive" | tar -x -C "$RUNNER_TEMP" -f -
rm "$archive"
native="$RUNNER_TEMP/lean-4.33.1-darwin/bin"
"$native/lean" --version | tee evidence/toolchain.txt
grep -F "$LEAN_REV" evidence/toolchain.txt
printf '%s\n' "$gnu" "$native" >> "$GITHUB_PATH"
