#!/usr/bin/env bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1
python3 universal-six-sections.py nine
python3 rank-six-heavy-graphs.py nine
python3 prepare-section-matchings.py nine
python3 inside-six-pivots.py nine
python3 internal-quotient-cap.py
python3 internal-whole-hosts.py
python3 coordinate-matching-orbits.py nine
python3 intrinsic-section-isomorphisms.py nine
python3 verify-nine-matching-maps.py
c++ -O3 -std=c++17 affine-general-partners.cpp -o affine-general
./affine-general < nine-final-input.txt > nine-cold-affine.tsv
python3 verify-complete-matching-outcomes.py nine-cold nine-final-input.txt nine-cold-affine.tsv
cmp nine-cold-all-affine-outcomes.tsv nine-split-all-affine-outcomes.tsv
