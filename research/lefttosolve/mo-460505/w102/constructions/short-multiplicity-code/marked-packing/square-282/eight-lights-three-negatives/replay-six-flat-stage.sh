#!/usr/bin/env bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1
python3 check-seven-cores.py
python3 six-flat-sections.py
python3 six-flat-partners.py
python3 enumerate-mandatory-partners.py
c++ -O3 -std=c++17 affine-fixed-partners.cpp -o affine-fixed
./affine-fixed < affine-partner-systems.txt > repeated-affine-fixed.tsv
cmp repeated-affine-fixed.tsv affine-fixed.tsv
python3 - <<'PY'
from pathlib import Path
rows=[line.split() for line in Path('affine-fixed.tsv').read_text().splitlines()]
actual=sorted(int(z[0]) for z in rows)
expected=sorted(int(t.split()[0]) for t in Path('affine-partner-systems.txt').read_text().splitlines())
assert len(rows)==52 and actual==expected and all(z[-1]=='0' and int(z[8])<2000000 for z in rows)
assert sum(int(z[6]) for z in rows)==14712 and sum(int(z[8]) for z in rows)==1789740
print('All 52 complete partner systems contradicted.')
PY
