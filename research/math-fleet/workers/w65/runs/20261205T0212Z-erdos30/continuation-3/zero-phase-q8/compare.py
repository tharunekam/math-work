"""Verify the two full histograms and recheck each C++ witness from its marks."""
import json
from itertools import combinations
from pathlib import Path
root=Path(__file__).parent
result=json.loads((root/'zero.json').read_text())
counts={}
for line in (root/'replay.txt').read_text().splitlines():
    order,*ns=line.split()
    counts[order]=list(map(int,ns))
witnesses={}
for line in (root/'witnesses.txt').read_text().splitlines():
    order,*xs=line.split()
    witnesses[order]=list(map(int,xs))
assert len(counts)==len(witnesses)==len(result['orders'])==6
for row in result['orders']:
    order=row['order']
    assert counts[order]==row['valid_by_cardinality']
    xs=witnesses[order]
    assert len(xs)==row['maximum']==14
    assert len({abs(a-b) for a,b in combinations(xs,2)})==91
    for pool in 'DE':
        ps=[x%63 for x in xs if order[x//63]==pool]
        assert len(ps)==len(set(ps)) and set(ps)<=set(result[pool])
print('Every cardinality count agrees in all six window orders; all six 14-mark C++ witnesses verified.')
