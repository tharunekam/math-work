#!/usr/bin/env bash
set -euo pipefail
packet=$1
mode=$2
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:-}"
printf 'source=%s\nmode=%s\n' "$GITHUB_SHA" "$mode"
lean --version
check_file() {
  local src=$1 name=$2 expected=${3:-} actual result
  actual=$(git hash-object "$src") || return 1
  if [[ -n "$expected" && "$actual" != "$expected" ]]; then
    printf 'source mismatch for %s: expected %s, checked-out blob %s\n' "$name" "$expected" "$actual" >&2
    return 1
  fi
  printf 'module=%s git_blob=%s\n' "$name" "$actual"
  if grep -Ew 'sorry|admit|axiom|native_decide' "$src"; then return 1; fi
  cp "$src" "$out/$name.lean" || return 1
  result=0
  lean --root="$out" -j1 -DautoImplicit=false -o "$out/$name.olean" "$out/$name.lean" > "$out/$name.log" 2>&1 || result=$?
  cat "$out/$name.log"
  printf 'module_exit=%s:%s\n' "$name" "$result"
  [[ $result == 0 && -s "$out/$name.olean" ]] || return 1
  if grep -E 'sorryAx|error:|warning:' "$out/$name.log"; then return 1; fi
}
if [[ $mode == parity ]]; then
  root=$(dirname "$packet")
  code=0
  check_file "$root/index-obstructions/EvenShiftGap.lean" EvenShiftGap 77ad98b9068f2ce9382b42936ac83a91859067b1 || code=1
  check_file "$root/odd-index-gaps/OddIndexGaps.lean" OddIndexGaps a6ebfff6574673a6b038267b6ab924bcfc96ed58 || code=1
  exit "$code"
fi
for name in PorousBands LacunaryBands SumBands CoreFibonacciPorosity WindowCorollaries; do
  check_file "$packet/$name.lean" "$name"
done
if [[ $mode == exact ]]; then check_file "$packet/NatFibPorosity.lean" NatFibPorosity; fi
