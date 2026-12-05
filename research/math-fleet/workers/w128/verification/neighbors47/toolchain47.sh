#!/usr/bin/env bash
set -euo pipefail
curl -fLsS --retry 3 https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz -o "$RUNNER_TEMP/elan.tar.gz"
printf '%s  %s\n' 797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4 "$RUNNER_TEMP/elan.tar.gz" | sha256sum -c -
tar -xzf "$RUNNER_TEMP/elan.tar.gz" -C "$RUNNER_TEMP" elan-init
"$RUNNER_TEMP/elan-init" -y --no-modify-path --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
pin=leanprover/lean4:v4.33.1
elan toolchain install "$pin"
leanbin=$(ELAN_TOOLCHAIN="$pin" elan which lean)
"$leanbin" --version | grep -F '819816b2'
echo "LEAN_BIN=$leanbin" >> "$GITHUB_ENV"
