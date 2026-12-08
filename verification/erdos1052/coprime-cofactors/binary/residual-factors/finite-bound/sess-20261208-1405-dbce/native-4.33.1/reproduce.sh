#!/usr/bin/env bash
set -euo pipefail
if [ "$#" -lt 4 ] || [ "$#" -gt 5 ]; then
  echo 'Usage: reproduce.sh RESEARCH_CHECKOUT MATHLIB_CHECKOUT PINNED_LEAN_BIN NEW_OUTPUT [SHARED_LAKE_PROJECT]' >&2
  exit 2
fi
research=$(realpath "$1")
mathlib=$(realpath "$2")
lean_bin=$(realpath "$3")
output=$(realpath -m "$4")
driver=$(realpath "$(dirname "$0")/replay-native.py")
revision=1d6cc30741e4c5b7752ea80afa0f4f982044c5e1
mkdir "$output"
git -C "$research" show "$revision:verification/erdos1052/coprime-cofactors/binary/residual-factors/triple-exclusion/prepare_sources.py" > "$output/prepare_sources.py"
python3 "$output/prepare_sources.py" "$output/stage"
for module in BinaryResidualTripleExclusions BinaryLeastPrimeCertificates BinaryResidualFiniteBound; do
  git -C "$research" show "$revision:lemmas/$module.lean" > "$output/stage/$module.lean"
done
args=(--stage "$output/stage" --output "$output" --mathlib "$mathlib" --lean-bin "$lean_bin")
if [ "$#" -eq 5 ]; then args+=(--cache-project "$(realpath "$5")"); fi
python3 "$driver" "${args[@]}"
