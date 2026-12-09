#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for family in 1113 1122 1133 1223 1333 2233; do
  case "$family" in
    1113) flags="-DAA=1 -DBB=1 -DCC=1 -DDD=3 -DCOUNT=3851";;
    1122) flags="-DAA=1 -DBB=1 -DCC=2 -DDD=2 -DCOUNT=3968";;
    1133) flags="-DAA=1 -DBB=1 -DCC=3 -DDD=3 -DCOUNT=4591";;
    1223) flags="-DAA=1 -DBB=2 -DCC=2 -DDD=3 -DCOUNT=4777";;
    1333) flags="-DAA=1 -DBB=3 -DCC=3 -DDD=3 -DCOUNT=5063";;
    2233) flags="-DAA=3 -DBB=2 -DCC=2 -DDD=3 -DCOUNT=5304";;
  esac
  g++ -std=c++20 -O3 $flags producer.cpp -o "$tmp/producer"
  g++ -std=c++20 -O3 $flags verifier.cpp -o "$tmp/verifier"
  for shard in {0..7}; do
    "$tmp/producer" 8 "$shard" > "$tmp/producer.tsv"
    "$tmp/verifier" 8 "$shard" > "$tmp/verifier.tsv"
    python3 compare.py "$tmp/producer.tsv" "$tmp/verifier.tsv"
    cmp "$tmp/producer.tsv" "cases/$family-$shard.tsv"
  done
done
python3 check_inventory.py
