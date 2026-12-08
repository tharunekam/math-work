#!/bin/bash
set -euo pipefail
python - <<'PY'
from pathlib import Path
s=Path('base.cpp').read_text();p=s.index('bool dfs(')
s=s[:p]+Path('compressed-line.inc').read_text()+Path('union-subsets.inc').read_text()+Path('disjoint.inc').read_text()+s[p:]
s=s.replace('if(!fastline(b,rem))','if(!disjointLine(b,rem))')
Path('disjoint-base.cpp').write_text(s)
Path('disjoint-driver.cpp').write_text(Path('driver.cpp').read_text().replace('"base.cpp"','"disjoint-base.cpp"'))
PY
g++ -O3 -std=c++17 disjoint-driver.cpp -o disjoint
g++ -O3 -std=c++17 disjoint-control.cpp -o control
./control
./disjoint control
for i in 3310 3313 3317 3329 3333 3335; do ./disjoint "$i" 5000; done
