"""Verify records for every canonical diameter displacement through a chosen bound."""
import re
import sys
from math import isqrt
from pathlib import Path

k=int(sys.argv[1])
bound=int(sys.argv[2])
root=Path(__file__).resolve().parent
records={}
for path in (root/f'baseline_k{k}.log',root/f'scan_k{k}.log'):
    if not path.is_file(): continue
    for line in path.read_text().splitlines():
        r=re.fullmatch(r'D=(\d+) endpoint=(\d+),(\d+) lens=(\d+) k=(\d+) target=(\d+) nodes=(\d+) ms=(\d+) found=(\d+)',line)
        if not r: continue
        d,x,y,_,kk,target,nodes,_,found=map(int,r.groups())
        if d>bound: continue
        assert d==x*x+x*y+y*y and kk==k and target==2*k+2 and found==0
        assert (x,y) not in records
        records[(x,y)]=nodes
expected={(x,y) for x in range(1,isqrt(bound)+1) for y in range(x+1)
          if x*x+x*y+y*y <= bound}
missing=expected-set(records)
if missing:
    raise ValueError(f'Missing {len(missing)} diameters including {sorted(missing)[:3]}')
print(f'Complete k={k}, n={2*k+2}, diameter²≤{bound}: {len(records)} endpoint vectors, {sum(records.values())} search nodes, no counterexamples.')
