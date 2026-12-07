#!/usr/bin/env bash
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
cp "$src"/*.py "$src"/*.cpp "$src"/rank2_verified_survivors.tsv "$tmp/"
cd "$tmp"
python3 --version
g++ --version | head -n 1
python3 rank1_d6.py > rank1_strict.json 2>rank1_strict.log
python3 - <<'PY'
import json
j=json.load(open('rank1_strict.json'))
assert len(j['cases'])==32
assert all(not c.get('clique') for c in j['cases'])
PY
python3 verify_rank1_strong.py | tee rank1_strong.log
grep -Fx 'PASS all 32 cases: no 27-clique; total calls 1411' rank1_strong.log
g++ -O3 -std=c++20 rank2_d6.cpp -o rank2_d6
./rank2_d6 32 rank2_cases.tsv 2>rank2_progress.log | tee rank2_stdout.log
grep -Fx 'pairs=67098 unique=56370 degenerate=1468 greedy_excluded=53763 exact_excluded=123 surviving=1016 nodes=35943' rank2_stdout.log
python3 rank2_inventory.py rank2_odd_planes.tsv | tee rank2_inventory.log
grep -Fx 'first_rows 31 primitive_projective_rows 28684 pair_presentations 67098 unique_planes 56370 odd_feasible_planes 54291' rank2_inventory.log
g++ -O3 -std=c++20 verify_rank2_d6.cpp -o verify_rank2_d6
./verify_rank2_d6 rank2_odd_planes.tsv independent.tsv 2>rank2_verify_progress.log | tee rank2_verify.log
grep -Fx 'planes=54291 degenerate=864 survivors=5 visits=990919' rank2_verify.log
cmp independent.tsv rank2_verified_survivors.tsv
python3 - <<'PY'
from rank2_inventory import wedge, odd
ws=set()
for line in open('rank2_cases.tsv'):
 t=list(map(int,line.split()))
 w=wedge(t[:6],t[6:12])
 if odd(w):ws.add(w)
assert ws=={tuple(map(int,l.split())) for l in open('independent.tsv')}
print('PASS producer and independent five survivor wedges match')
PY
python3 triple_plane.py
python3 triple_block.py
python3 - <<'PY'
import json
x=json.load(open('triple_cliques.json'))
assert len(x['maximal_cliques'])==8 and all(len(c)==33 for c in x['maximal_cliques'])
assert all(not c['uncovered'] for c in json.load(open('triple_block_cert.json')))
PY
python3 verify_triple_plane.py | tee triple_verify.log
grep -Fx 'PASS exact 32-cliques 264 search calls 4193 witness coverage [240, 240, 240, 60, 120, 60, 60]' triple_verify.log
sha256sum rank2_cases.tsv rank2_odd_planes.tsv independent.tsv triple_cliques.json triple_block_cert.json
echo 'PASS dimension-six rank <= 2 computational exclusion'
