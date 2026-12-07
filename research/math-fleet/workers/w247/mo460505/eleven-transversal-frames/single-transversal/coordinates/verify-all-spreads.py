"""Verify the matrices, parameter groups and exact depth totals in the no-spread census."""
from pathlib import Path
import json

here=Path(__file__).resolve().parent
matrices=[]
for i in range(4):
    matrices+=json.loads((here.parent/f'matrices-{i}.json').read_text())
groups=[[] for _ in range(7)]
for i,source in enumerate(matrices):
    M=[[int(v) for v in row] for row in source.split('/')]
    if any(all(row[j]==1 for row in M) for j in range(12)):
        continue
    groups[sum(3 not in row for row in M)].append(i)
assert [len(g) for g in groups]==[565,399,342,230,110,21,6]
files=['all-565-native','one-arc-orbit','two-arc-orbits','three-arc-orbits',
       'four-arc-orbits','five-arc-orbits','six-arc-orbits']
nodes=0;totals=[0]*7
for k,name in enumerate(files):
    rows=[json.loads(s) for s in (here/(name+'.jsonl')).read_text().splitlines()]
    ids=[r['index'] for r in rows]
    expected=list(range(565)) if k==0 else groups[k]
    assert sorted(ids)==expected
    for r in rows:
        assert sorted(r['order'])==list(range(6))
        assert len(r['layers'])==len(r['rows'])==7
        assert r['layers'][-1]==0 and 'blocks' not in r
        assert r['nodes']==sum(r['rows'])
    n=sum(r['nodes'] for r in rows)
    depths=[sum(r['layers'][j] for r in rows) for j in range(7)]
    print(k,len(rows),n,depths)
    nodes+=n;totals=[t+d for t,d in zip(totals,depths)]
assert nodes==9503077979 and totals==[0,5744,246252,43598593,1152329,10,0]
print('Total:',sum(map(len,groups)),nodes,totals)
