#!/usr/bin/env bash
set -euo pipefail
source_dir=$(cd "$(dirname "$0")" && pwd)
problem_dir=$(dirname "$source_dir")
lean_arg=${1:-lean}
lean_path=$(command -v "$lean_arg")
case "$lean_path" in
  /*) ;;
  *) lean_path=$(cd "$(dirname "$lean_path")" && pwd)/$(basename "$lean_path") ;;
esac
version=$("$lean_path" --version)
echo "$version"
case "$version" in
  *'4.33.1'*'819816b2e0a3bf405af45ae5c7af2491d8f5bee6'*) ;;
  *) echo 'This certificate uses Lean 4.33.1 at 819816b2.' >&2; exit 1 ;;
esac
stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT
cp "$problem_dir/PrefixTransplant.lean" "$problem_dir/SortedTripleMask.lean" "$stage/"
cp "$problem_dir/extremal-kernel/SparseTripleHash.lean" "$stage/"
modules=(
  PrefixTransplant SortedTripleMask SparseTripleHash ThreeHalvesFinitePacked
  ThreeHalvesZero ShortPowerWalk PowerGapDefs PowerGapCertificate PowerTermWalk
  SharpPowerGap FloorTripleDifference ThreeHalvesSeparation PowerZeroShape
  IndexedB3 PowerSlots PowerSmallWindow PowerLargeWindow ThreeHalvesTail
)
for module in "${modules[@]:3}"; do
  cp "$source_dir/$module.lean" "$stage/"
done
cd "$stage"
export LEAN_PATH="$stage"
for module in "${modules[@]}"; do
  sha256sum "$module.lean"
  echo "lean -j1 -DElab.async=false -o $module.olean $module.lean"
  "$lean_path" -j1 -DElab.async=false -o "$module.olean" "$module.lean"
done
