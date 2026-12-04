"""Bound the index of the rank-six subgroup using exact heights on its rounding cube."""
from ast import literal_eval
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from math import factorial
import json
import sympy as s
here = Path(__file__).resolve().parent
k = json.loads((here/"r12/projective.json").read_text())["height_difference_lower_error_bound"]
assert k == 58
tuples = json.loads((here.parents[1]/"general/ratio12-arch/duplication.json").read_text())
assert max(tuples["one_norms"])<sum(F(30)**i/factorial(i) for i in range(120))
N=28
ln2lo = 2 * sum(F(1, (2*i+1)*3**(2*i+1)) for i in range(N))
ln2hi = ln2lo + F(9,4*(2*N+1)*3**(2*N+1))
hi,lo={},{}
for line in (here.parents[1]/"general/ratio12-arch/height_bits.txt").read_text().splitlines():
    i,j,b=literal_eval(line.removeprefix("HEIGHT BIT "))
    lo[i,j]=(b*ln2lo-k)/16384
    hi[i,j]=((b+1)*ln2hi+10)/16384
assert len(lo)==21
G=[[None]*6 for _ in range(6)]
for i in range(1,7):
    for j in range(i,7):
        bounds=(lo[i,i],hi[i,i]) if i==j else ((lo[i,j]-hi[i,i]-hi[j,j])/2,(hi[i,j]-lo[i,i]-lo[j,j])/2)
        G[i-1][j-1]=G[j-1][i-1]=bounds
mid=s.Matrix(6,6,lambda i,j:sum(G[i][j])/2)
err=max(sum((hi-lo)/2 for lo,hi in row)for row in G)
A=mid-(err+s.Rational(1,10**6))*s.eye(6)
assert all(A[:i,:i].det()>0 for i in range(1,7))
U=F(0)
for vertex in product((1,-1),repeat=6):
    z=F(0)
    for i in range(6):
        for j in range(6):
            sign=vertex[i]*vertex[j]
            z+=sign*G[i][j][int(sign>0)]/4
    U=max(U,z)
assert U<14
# e<11/4 by Taylor with positive geometric tail, proving exp(72)<10^32.
assert sum(F(1,factorial(i)) for i in range(6))+F(1,factorial(6))/(1-F(1,7))<F(11,4)
assert F(11,4)**72<10**32
assert 2*(2*10**32+1)**4<10**130
print(json.dumps({"global_height_errors":[58,10],"height_gram_min_gt":"1/1000000",
                  "rounding_cube_vertices":64,"rounded_coset_canonical_height_lt":14,
                  "rounded_coset_Kummer_height_lt":72,"index_upper_power10":130,
                  "uses_full_Mordell_Weil_basis":False,"uses_Magma_HeightConstant":False},indent=2))
