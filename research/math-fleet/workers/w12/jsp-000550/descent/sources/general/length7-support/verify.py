"""Assemble and audit the common numerical inequalities in the length-seven proof."""
from ast import literal_eval
from pathlib import Path
from hashlib import sha256
from collections import Counter
from itertools import product
from math import gcd
import json
p=Path(__file__).resolve().parent
rows=[literal_eval(v.removeprefix('AUX ')) for v in (p/'auxiliary.txt').read_text().splitlines()]
pairs=[(a,b) for a in range(1,8) for b in range(a+1,61) if gcd(a,b)==1 and 60%(a*b)==0]
assert len(pairs)==22
expected=[(a,b,c,d) for (a,b),(c,d) in product(pairs,product(range(-3,4),repeat=2))]
assert [tuple(row[:4]) for row in rows]==expected
maxnorm=0; maxtop=0; uniform=0
for a,b,c,d,ndig,top,degree in rows:
    assert ndig>0 and top>0 and 0<degree<=21
    maxnorm=max(maxnorm,ndig);maxtop=max(maxtop,top)
    constant=420**22*(720*a)**42*3**6
    uniform=max(uniform,len(str(constant))+ndig)
cut=json.loads((p/'cutoff.json').read_text())
assert cut['source_sha256']==sha256((p.parents[1]/'search2/complete_directions_v3.py').read_bytes()).hexdigest()
assert cut['maximum_denominator_decimal_exponent']==1000 and cut['root_isolation_decimal_digits']==2025
r=cut['result']
assert r['k']==7 and r['ratios']==22 and not r['solutions'] and r['counts']['directions']==r['counts']['scale_window_empty']
assert sorted((z['a'],z['b']) for z in r['sample_records'])==pairs
assert uniform<=745 and maxtop<=18 and maxnorm<=564
# For x>10^1000, z=x−c≥x−3>x/2, and W^22>=z/C.
assert 1000-uniform-1>22*11
print(json.dumps(dict(ratios=len(pairs),verified_cells=len(rows),required_jet_identities=6*len(rows),
    maximum_norm_decimal_digits=maxnorm,top_nonzero_cutoff_exponent=maxtop,
    row_constant_upper_exponent=uniform,packet_product_strict_lower_decimal_exponent=11,
    exact_direction_counts=r['counts']),indent=2))
