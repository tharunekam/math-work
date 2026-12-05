#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
helper=$(cd "$1" && pwd)
cd "$src"
g++ -O3 -std=c++17 scan.cpp -o scan
g++ -O3 -std=c++17 sparse.cpp -lgmpxx -lgmp -o sparse
g++ -O3 -std=c++17 cf.cpp -lgmpxx -lgmp -o cf
./scan 1 2048 1249999 > first.tsv 2> first.log
for pair in '2049 16384' '16385 32768' '32769 49152' '49153 65536'; do
    read -r lo hi <<< "$pair"
    ./scan "$lo" "$hi" 1249999 > "x$lo.tsv" 2> "x$lo.log"
done
python classes.py 2048 1000000000000 > sparse-streams.tsv 2> sparse-streams.log
./sparse < sparse-streams.tsv > sparse.tsv 2> sparse.log
python cf_classes.py 1 2048 > cf-classes.tsv
for exp in 150 2000; do
    ./cf "$exp" < cf-classes.tsv > "cf$exp.tsv" 2> "cf$exp.log"
done
for pair in '2049 16384' '16385 32768' '32769 49152' '49153 65536' '65537 114688' '114689 163840' '163841 212992' '212993 262144'; do
    read -r lo hi <<< "$pair"
    python cf_classes.py "$lo" "$hi" | ./cf 150 > "cfwide$lo.tsv" 2> "cfwide$lo.log"
done
python receipt.py > receipt.json
python project.py "$helper" 2000 cf2000.tsv cfwide*.tsv > projections.jsonl
python square_middle.py "$helper" > square-middle.json
lean Convergents.lean > lean-check.txt
