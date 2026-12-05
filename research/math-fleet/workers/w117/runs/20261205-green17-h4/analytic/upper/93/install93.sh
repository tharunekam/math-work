#!/usr/bin/env bash
set -euo pipefail
curl -fLsS --retry 3 https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz -o "$RUNNER_TEMP/elan.tgz"
printf '%s  %s\n' 797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4 "$RUNNER_TEMP/elan.tgz" | sha256sum -c -
tar -xzf "$RUNNER_TEMP/elan.tgz" -C "$RUNNER_TEMP" elan-init
"$RUNNER_TEMP/elan-init" -y --no-modify-path --default-toolchain leanprover/lean4:v4.33.1
export PATH="$HOME/.elan/bin:$PATH"
lean --version | tee results/lean-version.txt
grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 results/lean-version.txt
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
