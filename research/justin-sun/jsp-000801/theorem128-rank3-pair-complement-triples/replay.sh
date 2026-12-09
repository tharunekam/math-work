#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 check_inventory.py
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for family in 112 123 233; do
  case $family in
    112) dir=ap; flags="";;
    123) dir=other; flags="-DAA=1 -DBB=2 -DCC=3 -DCOUNT=2316";;
    233) dir=other; flags="-DAA=2 -DBB=3 -DCC=3 -DCOUNT=2501";;
  esac
  g++ -std=c++20 -O3 $flags "$dir/producer.cpp" -o "$tmp/p"
  g++ -std=c++20 -O3 $flags "$dir/verifier.cpp" -o "$tmp/v"
  for shard in $(seq 0 7); do
    "$tmp/p" 8 "$shard" > "$tmp/producer.tsv"
    "$tmp/v" 8 "$shard" > "$tmp/verifier.tsv"
    python3 "$dir/compare.py" "$tmp/producer.tsv" "$tmp/verifier.tsv"
    cmp "$tmp/producer.tsv" "cases/$family-$shard.tsv"
  done
done
