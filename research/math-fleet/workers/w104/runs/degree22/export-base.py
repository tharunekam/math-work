"""Read the certified n=22 census, enumerate the surviving canonical base orbits."""
from math import gcd
from pathlib import Path
import csv, sys
table=Path(sys.argv[1])
output=Path(sys.argv[2])
q=1<<11
M=q*q-1
def normalized(d):
    return min(((d<<k)%(q-1), min((d<<k)%(q+1),(-(d<<k))%(q+1))) for k in range(11))
def least(d):
    return min((d<<k)%M for k in range(22))
with (table/'slice.csv').open() as f:
    survivors={(int(r['subfield']),int(r['torus'])) for r in csv.DictReader(f) if r['verdict']=='survives'}
keys=set()
with (table/'residual.tsv').open() as f:
    for row in f:
        s,r,d,si,ri=map(int,row.split())
        assert normalized(d)==(s,r) and normalized(pow(d,-1,M))==(si,ri)
        keys.add((s,r))
with (table/'final.csv').open() as f:
    covered=set()
    for row in csv.DictReader(f):
        assert row['status']=='6'
        d=int(row['d'])
        covered.update((normalized(d),normalized(pow(d,-1,M))))
    assert keys==covered
assert keys<=survivors
standards=survivors-keys
result=set()
for s,r in standards:
    d=s+(q-1)*(((r-s)*(q//2))%(q+1))
    assert d%(q+1)==r and d%(q-1)==s
    result.add(least(d))
assert len(result)==len(standards)==21
with output.open('w') as f:
    f.write('d,orbit_size,uniformity_or_lower_bound,output,x0,x1,x2\n')
    for d in sorted(result):f.write(f'{d},22,4,,,,\n')
