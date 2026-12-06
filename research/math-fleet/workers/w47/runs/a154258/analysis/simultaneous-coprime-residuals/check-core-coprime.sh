#!/usr/bin/env bash
set -euo pipefail
catalog=$1
k=$2
case "$k" in 7|8) ;; *) exit 2;; esac
out=$(mktemp -d)
cp "$catalog"/*.lean "$out/"
python3 -I "$catalog/generate-residue-instances.py" "$catalog/descending-residue-trees.json" "$out"
python3 -I "$catalog/generate-core-coprime.py" "$catalog/descending-residue-trees.json" "$out"
python3 -I "$catalog/split-direct-rows.py" "$k" "$out" "$out"
python3 -I "$catalog/split-core-sharp.py" "$catalog/CoreSharp$k.lean" "$out"
cd "$out"
export LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
build() {
  local unit=$1
  local source="$unit.lean"
  sha256sum "$source"
  printf 'lean -j1 --root=. -DautoImplicit=false -o %s.olean %s\n' "$unit" "$source"
  lean -j1 --root=. -DautoImplicit=false -o "$unit.olean" "$source" 2>&1 | tee "$unit.log"
  test "$(head -c5 "$unit.olean")" = olean
  if grep -En '(warning|error)(\([^)]*\))?:|sorryAx' "$unit.log"; then exit 1; fi
  echo "accepted $unit"
}
for unit in CoreResidueCover CheckedRanges CoreResidualArithmetic CoreCandidateCatalog CoreDirectCoprimeRows CorePigeon CoreSmallObstruction; do build "$unit"; done
while IFS= read -r unit; do build "$unit"; done <"CoreSharp$k-order.txt"
while IFS= read -r unit; do
  if [[ $unit == Catalog"$k"Parity* ]]; then build "$unit"; fi
done <graph-order.txt
for part in "$k-0" "$k-1" "small-$k"; do
  while IFS= read -r unit; do build "$unit"; done <"core-$part-order.txt"
done
build "Core${k}Coprime"
build "CoreExact$k"
