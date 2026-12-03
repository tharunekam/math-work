#!/bin/sh
set -eu
cd "$(dirname "$0")"
export OPENBLAS_NUM_THREADS=1
c++ -O3 -std=c++17 -Wall -Wextra cover.cpp -o cover
c++ -O3 -std=c++17 -Wall -Wextra search.cpp -o search
python - <<'PY'
from wheel import fib_shifts
from pathlib import Path
for n in (30_000_001,1_000_000_001,100_000_000_000_001):
    Path(f'shifts-{n}.txt').write_text('\n'.join(map(str,fib_shifts(n)))+'\n')
PY
./cover shifts-30000001.txt 71 1 14000000 > certified-30000001-71-1.json
./cover shifts-1000000001.txt 97 2 35000000 > certified-1000000001-97-2.json
./cover shifts-100000000000001.txt 101 3 14000000 > certified-100000000000001-101-3.json
python wheel.py 1000000001 low --width 768 > low-wheel.json
python wheel.py 3000000001 lowplus 19 29 --width 3072 > lowplus-wheel.json
python wheel.py 100000000001 mid 19 23 --width 1024 > mid-wheel.json
python wheel.py 300000000001 midplus 19 29 89 --width 1024 > midplus-wheel.json
python wheel.py 100000000000001 high 19 23 29 31 --width 768 > high-wheel.json
./search low.txt 1000000001 3000000000 10 > low-cap10.txt
./search lowplus.txt 3000000001 100000000000 10 > lowplus-cap10.txt
./search mid.txt 100000000001 300000000000 10 > mid-cap10.txt
./search midplus.txt 300000000001 10000000000000 10 > midplus-cap10.txt
./search high.txt 100000000000001 300000000000000 10 > high-cap10.txt
./search lowplus.txt 3000000001 100000000000 7 lowplus-below7.txt > lowplus-cap7.txt
./search midplus.txt 300000000001 10000000000000 7 midplus-below7.txt > midplus-cap7.txt
python verify.py
