"""Exact finite arithmetic for a rank-four, five-cusp affine Chabauty calculation."""
import json,math
from fractions import Fraction as F
from math import comb,prod
p=37
def D(t):return 9*t**6+32*t**5-100*t**3+32*t+36
def q(t):return t**5-2
def u(t):return 5*(t**3-2)
allp=[(t,z)for t in range(p)for z in range(p)if (z*z-D(t))%p==0]
punct=[(t,u(t)%p)for t in range(p)if q(t)%p==0]
pstar=(8*pow(7,-1,p)%p,-822*pow(343,-1,p)%p)
assert pstar in allp and pstar not in punct and pstar[1]!=0
assert all((6*9*t**5+160*t**4-300*t*t+32)%p for t in range(p)if D(t)%p==0)
import sympy as sp
T=sp.symbols('T')
assert sp.gcd(sp.Poly(D(T),T,modulus=p),sp.Poly(sp.diff(D(T),T),T,modulus=p)).degree()==0
assert sp.gcd(sp.Poly(q(T),T,modulus=p),sp.Poly(u(T),T,modulus=p)).degree()==0
assert sp.expand(u(T)**2-D(T)-16*(T**5-2)*(T-2))==0
def C(a,b,h):return sum(comb(j+b-1,b-1)*comb(h-2*j+a,a)for j in range(h//2+1))
def independent(a,b,h):
 row=[1]+[0]*h
 for w in [1]*a+[2]*b:
  for j in range(w,h+1):row[j]+=row[j-w]
 return [sum(row[:j+1])for j in range(h+1)]
L,G=[independent(a,b,36) for a,b in [(2,5),(4,2)]]
assert all(L[i]==C(2,5,i) and G[i]==C(4,2,i)for i in range(37))
first=next(j for j in range(37)if L[j]>G[j]);assert first==36
cy=len(allp)+2-len(punct)
def integerbound(m):
 return 2*cy*16**m*prod(1+L[j]-L[j-1] for j in range(1,m))
print(json.dumps(dict(p=p,signed_overlap_disk=pstar,projective_point_count=len(allp)+2,rational_cusps=punct,affine_point_count=cy,
    quotient_cusps=dict(geometric=5,closed=1,real=1,complex_pairs=2),rank=4,genus=2,picard_rank=1,
    modified_rank_criterion=dict(linear=0,quadratic=1),weight36_dimensions=[L[36],G[36]],first_strict_weight=first,
    simple_Hilbert_vanishing_relations_at_least=L[36]-G[36],weighted_implicit_bound=8,
    local_Hilbert_coefficients_to_weight8=[L[0]]+[L[j]-L[j-1]for j in range(1,9)],
    rough_upper_integral_points_each_reduction_type_weight8=integerbound(8),
    rough_upper_integral_points_each_reduction_type_weight36=integerbound(36),original_solved=False),indent=2))
