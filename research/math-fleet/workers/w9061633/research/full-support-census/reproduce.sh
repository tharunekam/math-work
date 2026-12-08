#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${1:-"$PWD/replay"}
mkdir -p "$out"
out=$(cd "$out" && pwd)
gen=${GENBG:-nauty-genbg}
cc=${CXX:-c++}
"$cc" -O3 -std=c++20 "$here/large-graph6.cpp" -o "$out/large-graph6"
"$cc" -O3 -std=c++20 "$here/cyclic-portable.cpp" -o "$out/cyclic-portable"
"$cc" -O3 -std=c++20 "$here/verify-full-colorings.cpp" -o "$out/verify-full-colorings"
cd "$out"
for rank in 6 7 8 9 10 11; do
  lo=$((3*rank))
  hi=$((3*rank+(23-2*rank)/3))
  "$gen" -g -d1:3 -D6:5 -Z1 13 "$rank" "$lo:$hi" 2>"nauty-$rank.log" |
    tee >(sha256sum > "graph6-$rank.sha256") |
    ./large-graph6 "$rank" >"full-hard-$rank.csv" 2>"hard-$rank.log"
  ./cyclic-portable "$here/menu.txt" <"full-hard-$rank.csv" | gzip -cn >"nauty-cyclic-$rank.txt.gz"
  gzip -dc "nauty-cyclic-$rank.txt.gz" | ./verify-full-colorings "$rank" "full-hard-$rank.csv" | tee "tested-$rank.log"
done
python3 "$here/pack.py" "$out" "$out/all-colorings.tsv.gz"
cmp "$out/all-colorings.tsv.gz" "$here/all-colorings.tsv.gz"
