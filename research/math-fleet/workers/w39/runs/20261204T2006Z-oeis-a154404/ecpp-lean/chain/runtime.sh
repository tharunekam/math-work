#!/usr/bin/env bash
set -euo pipefail
bootstrap=evidence/cleanup/mo387302-checker-refresh-20261204/inputs/runtime/elan-init.sh
echo "a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53  $bootstrap" | sha256sum -c -
bash "$bootstrap" -y --no-modify-path --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
elan toolchain install leanprover/lean4:v4.33.1
cd formal
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.33.1"
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake exe cache get
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
lake env lean --version
