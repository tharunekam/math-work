"""Exclude the k=4/5 affine section together with both other split roots.

U=801u+989, Z=3Y satisfy U^2-89 Z^2=-80000. Multiplication by
h+j sqrt(89) preserves this equation, with h=500001, j=53000.
The inverse sends (U,Z)>0 to (hU-89jZ,hZ-jU); its Z is positive
and its U is smaller than U. Stop at the first (U,Z)>0 for which
hU<=89jZ. Squaring and using the norm equation gives
89 Z^2 <= 80000 h^2. We can enumerate all such reduced points directly.
"""
from math import isqrt
from pathlib import Path
import json

D, n = 89, 80000
h, j = 500001, 53000
M = 80100
assert h*h - D*j*j == 1

limit = isqrt(n*h*h // D)
bases = []
for z in range(1, limit + 1):
    sq = D*z*z - n
    if sq <= 0:
        continue
    x = isqrt(sq)
    if x*x == sq and h*x <= D*j*z:
        bases.append((x,z))

results = []
counts = dict(basic=0, t_integral=0, section_integral=0, both=0)
for x,z in sorted(bases):
    p,q = start = (x % M, z % M)
    period, hits = 0, []
    while True:
        if (p-989) % 801 == 0 and q % 3 == 0:
            u = (p-989) // 801
            counts["basic"] += 1
            counts["t_integral"] += (16*u-1) % 25 == 0
            counts["section_integral"] += (9*u+6) % 4 == 0
            if u % 100 == 86:
                counts["both"] += 1
                hits.append(period)
        p,q = (h*p+D*j*q) % M, (j*p+h*q) % M
        period += 1
        if (p,q) == start:
            break
    results.append(dict(base=[x,z],period=period,indices=hits))
assert counts["both"] == 0
out = dict(norm=-n,unit=[h,j],modulus=M,largest_reduced_Z=limit,
           reduced_points=len(results),orbits=results,counts=counts)
Path(__file__).with_name("exceptional-linear-pell.json").write_text(
    json.dumps(out,indent=2)+'\n')
print({key:value for key,value in out.items() if key!="orbits"})
