#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=${1:-replay-output}
mkdir -p "$out"
g++ -std=c++17 -O3 scan_explicit64.cpp -o "$out/scan"
g++ -std=c++20 -O3 -march=native normalized_wheels.cpp -o "$out/normalized"
python interval_crt.py --prefix "$out/interval-61-a" --sizes 3,3,5,6,7,8,8,8,8,8 --seed 396165
python interval_crt.py --prefix "$out/interval-61-b" --sizes 4,5,7,9,12,13,14,14,15,15,16,16 --seed 396166
python coupled_interval_crt.py --keep 30000 --rounds 4 --prefix "$out/interval-61-coupled30"
for tail in 1,8,7 1,8,52 1,23,38 2,3,7; do
  python coupled_interval_crt.py --keep 16000 --rounds 3 --tail "$tail" --prefix "$out/interval-alt-${tail//,/-}"
done
for family in interval-61-a interval-61-b interval-61-coupled30 interval-alt-1-8-7 interval-alt-1-8-52 interval-alt-1-23-38 interval-alt-2-3-7; do
  "$out/scan" "$out/$family.bin" "$out/$family.shifts" 8 997 "$out/$family-cut8.tsv"
  cmp "$out/$family-cut8.tsv" "$family-cut8.tsv"
  cmp "$out/$family.json" "$family.json"
done
python audit_interval_cases.py "$out" "$out/interval-union-receipt.json"
cmp interval-union-receipt.json "$out/interval-union-receipt.json"
python shared_anchor_family.py "$out/two-observed-shared"
"$out/scan" "$out/two-observed-shared.bin" "$out/two-observed-shared.shifts" 15 997 "$out/two-observed-shared-low.tsv"
cmp "$out/two-observed-shared-low.tsv" two-observed-shared-low.tsv
cmp "$out/two-observed-shared.json" two-observed-shared.json
python exact_small_candidate.py 2523160024954220605 --output "$out/two-observed-min.json" > /dev/null
cmp "$out/two-observed-min.json" two-observed-min.json
for seed in normalized-band-study/*.seed; do
  read -r r m s < "$seed"
  label=$(basename "$seed" .seed)
  "$out/normalized" search 2305843009213693952 4611686018427387903 "$r" "$m" "$seed" 6000 7 97 8 > "$out/$label.jsonl" 2> "$out/$label.log"
  cmp "$out/$label.jsonl" "normalized-band-study/$label.jsonl"
  cmp "$out/$label.log" "normalized-band-study/$label.log"
done
