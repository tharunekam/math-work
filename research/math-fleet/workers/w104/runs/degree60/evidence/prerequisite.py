"""Rebuild the complete degree-30 slice inventory from the tested lower fields."""
import csv
import gzip
import math
import sys
from pathlib import Path
from project import standard, orbit

root=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent

def winners(n):
    with (root/f'base{n}.csv').open() as f:
        return {int(row['d']) for row in csv.DictReader(f) if row['uniformity_or_lower_bound'] in ('2','4')}

assert winners(12)==standard(12)
for n in [6,10,15]:assert len(winners(n))=={6:3,10:13,15:21}[n]
smaller={n:set.union(*(orbit(x,n) for x in winners(n))) for n in (6,10)}
q=2**15;A=q-1;H=q+1;M=q*q-1

def crt(s,r):return s+A*((r-s)*pow(A,-1,H)%H)

expected=set()
for s in winners(15):
    for r in range(1,q//2+1):
        if math.gcd(r,H)!=1:continue
        d=crt(s,r)
        if all(d%(2**n-1) in e for n,e in smaller.items()):expected.add((s,r))
open_rows=set();total=set()
raw=root/'slice30.csv'
f=raw.open() if raw.exists() else gzip.open(str(raw)+'.gz','rt')
with f:
    for row in csv.DictReader(f):
        sr=(int(row['subfield']),int(row['torus']))
        assert sr not in total
        total.add(sr)
        if row['verdict']=='survives':open_rows.add(min(orbit(crt(*sr),30)))
        else:assert row['verdict']=='6'
assert total==expected and len(expected)==54450
residual={min(orbit(int(line.split()[2]),30)) for line in (root/'residual30.tsv').read_text().splitlines()}
assert len(residual)==110 and residual.isdisjoint(standard(30)) and open_rows==standard(30)|residual
print('degree30_exact_inventory=54450 slice_negatives=54323 standard_survivors=17 nonstandard_residuals=110')
