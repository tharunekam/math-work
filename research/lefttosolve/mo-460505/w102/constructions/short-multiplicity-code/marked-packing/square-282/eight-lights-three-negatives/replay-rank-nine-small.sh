#!/usr/bin/env bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1
python3 canonical-ten-models.py
c++ -O3 -std=c++17 original-positive-precursors.cpp -o original-precursor
./original-precursor standard-ten.txt rank-nine-small-pre.tsv rank-nine-small-pre.bin 9 3 0 84
c++ -O3 -std=c++17 polar-rank-nine-precursors.cpp -o polar9
./polar9 > polar-nine-replayed.tsv
cmp polar-nine-agreement.tsv polar-nine-replayed.tsv
c++ -O3 -std=c++17 precursor-to-six.cpp -o precursor-six
for i in 1 3 4; do
 ./precursor-six rank-nine-small-pre.bin "rank-nine-layout-$i-six.tsv" "rank-nine-layout-$i-count.tsv" "$i"
done
python3 normalize-ten-small-kernels.py
python3 disjoint-six-sections.py ten-small
python3 rank-six-heavy-graphs.py ten-small
python3 - <<'PY'
import json
a=json.load(open('ten-small-six-flat-census.json'))['counts']
b=json.load(open('ten-small-six-flat-heavy.json'))['counts']
assert (a['cores'],a['pivots'],a['cap'],a['lift'])==(1488,0,27120,2240)
assert (b['sections'],b['raw_graphs'])==(2240,0)
PY
