#!/usr/bin/env bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1
python3 layouts-282.py
python3 count-three-negative-forms.py
python3 build-kernel-inputs.py 9
python3 canonical-kernel-flats.py
c++ -O3 -std=c++17 nine-to-seven-kernels.cpp -o nine-to-seven
c++ -O3 -std=c++17 canonical-kernels-nine.cpp -o canonical-kernels
./nine-to-seven kernel-9.txt nine-rank7-census.tsv nine-rank7-positives.tsv
./canonical-kernels standard-nine.txt standard-seven-census.tsv standard-seven-positive.tsv 0 2
for rank in 5 7 8 9
do
 ./canonical-kernels standard-nine.txt standard-r"${rank}"-census.tsv standard-r"${rank}"-positive.tsv "${rank}" 3
done
python3 compare-canonical-nine.py
cp nine-kernel-rosters.json reference-nine-rosters.json
python3 encode-nine-kernels.py
cmp nine-kernel-rosters.json reference-nine-rosters.json
