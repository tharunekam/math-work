"""Checks for the six additional coefficient triples from Dujella Problem 1.5 beyond the 210-curve catalog."""
from math import isqrt,prod
import json
cs=[(1,8,28440881),(3,19,7858099),(1,11,316075),(1,84,10333),(1,571,27409),(1,119191,1183924204)]
rows=[]
for a,b,c in cs:
    rr=[-a*b,-a*c,-b*c]
    ds=[prod(i-j for j in rr if i!=j) for i in rr]
    assert all(i<0 or isqrt(i)**2<i for i in ds)
    for p in [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]:
        residues=[]
        for x in range(p):
            F=prod(x-u for u in rr)
            Fp=sum(prod(x-v for v in rr if v!=u) for u in rr)
            Fpp=2*sum(x-u for u in rr)
            residues.append((2*F*Fpp-Fp*Fp)%p)
        if all(residues):break
    else:raise AssertionError('need rational-root factorization')
    rows.append(dict(abc=[a,b,c],branch_derivatives=ds,psi3_no_root_mod=p))
print(json.dumps(rows,indent=2))
