"""Verify the 267 one-clause deletions of the projected original finite certificate."""
from pathlib import Path
import json
root=Path(__file__).resolve().parent
source=(root/'projected-267.cnf').read_text().splitlines()
assert source[0]=='p cnf 278 267'
rows=[list(map(int,l.split()[:-1])) for l in source[1:]]
p=json.loads((root/'minimal-unsat-witnesses.json').read_text())
assert len(rows)==len(p['witnesses'])==267
for i,w in enumerate(p['witnesses'],1):
    assert w['removed_clause']==i
    red=set(w['red_dimacs']);assert len(red)==len(w['red_dimacs']) and all(1<=x<=278 for x in red)
    failed=[j for j,c in enumerate(rows,1) if not any((abs(x) in red)==(x>0) for x in c)]
    assert failed==[i]==w['projected_clauses_violated']
print('All 267 single-clause deletions admit verified projected colorings.')
