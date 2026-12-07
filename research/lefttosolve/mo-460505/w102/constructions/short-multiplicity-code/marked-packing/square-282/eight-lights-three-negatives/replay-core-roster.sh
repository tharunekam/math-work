#!/usr/bin/env bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1
python3 layouts-282.py
python3 count-three-negative-forms.py
python3 build-kernel-inputs.py 7
python3 build-kernel-inputs.py 8
c++ -O3 -std=c++17 seven-dimensional-kernels.cpp -o seven-kernel
c++ -O3 -std=c++17 eight-dimensional-kernels.cpp -o eight-kernel
./seven-kernel kernel-7.txt check-seven-census.tsv check-seven-positive.tsv
cmp check-seven-census.tsv seven-kernel-census.tsv
cmp check-seven-positive.tsv seven-kernel-positives.tsv
python3 independent-seven-quotients.py
./eight-kernel kernel-8.txt check-eight-census.tsv check-eight-positive.tsv
cmp check-eight-census.tsv eight-kernel-census.tsv
python3 - <<'PY'
import hashlib,json,zlib,base64,pathlib
p=json.load(open('eight-positive-cores.json'))
b=pathlib.Path('check-eight-positive.tsv').read_bytes()
assert hashlib.sha256(b).hexdigest()==p['sha256'] and b==zlib.decompress(base64.b64decode(p['bytes_zlib_base64']))
print(len(b.splitlines()),'physical augmented C=2 cores verified')
PY
