#!/usr/bin/env bash
set -euo pipefail
cd formal
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(jq -er '.packages[] | select(.name=="mathlib") | .rev' lake-manifest.json)" = 0df444a360eaa60ab8c11dca51a86af692955474
installer="$RUNNER_TEMP/four-color-elan"
mkdir -p "$installer"
curl --fail --show-error --silent --location --retry 3 --max-time 180 \
  https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz -o "$installer/elan.tar.gz"
echo "797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4  $installer/elan.tar.gz" | sha256sum -c -
tar -xzf "$installer/elan.tar.gz" -C "$installer"
export ELAN_HOME="$RUNNER_TEMP/four-color-elan-home"
"$installer/elan-init" -y --no-modify-path --default-toolchain none
"$ELAN_HOME/bin/elan" toolchain install "$(cat lean-toolchain)"
compiler_bin=$(dirname "$("$ELAN_HOME/bin/elan" which lean)")
echo "$compiler_bin" >> "$GITHUB_PATH"
export PATH="$compiler_bin:$PATH"
lean --version
lake exe cache get Mathlib.Tactic
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
cd "$GITHUB_WORKSPACE"
test "$(git -C worker rev-parse HEAD)" = "$GITHUB_SHA"
