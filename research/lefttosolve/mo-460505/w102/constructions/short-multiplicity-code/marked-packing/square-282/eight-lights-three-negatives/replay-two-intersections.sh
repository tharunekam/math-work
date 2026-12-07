#!/usr/bin/env bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1
python3 canonical-eight-models.py
c++ -O3 -std=c++17 canonical-kernels-eight.cpp -o eight-std
./eight-std standard-eight.txt eight-secondary-six.tsv eight-secondary-six-cores.tsv 0 2
./eight-std standard-eight.txt eight-secondary-seven.tsv eight-secondary-seven-cores.tsv 0 1
if [[ ! -s eight-kernel-positives.tsv ]];then
 python3 - <<'PY'
import json,zlib,base64,pathlib
p=json.load(open('eight-positive-cores.json'));pathlib.Path('eight-kernel-positives.tsv').write_bytes(zlib.decompress(base64.b64decode(p['bytes_zlib_base64'])))
PY
fi
python3 compare-eight-kernels.py
python3 universal-six-sections.py eight
python3 rank-six-heavy-graphs.py eight
python3 prepare-section-matchings.py eight
c++ -O3 -std=c++17 affine-general-partners.cpp -o affine-general
./affine-general < eight-matching-input.txt > eight-fresh-affine.tsv
cmp eight-fresh-affine.tsv eight-all-affine-outcomes.tsv
python3 verify-complete-matching-outcomes.py eight eight-matching-input.txt eight-fresh-affine.tsv
