from fractions import Fraction as F
from itertools import combinations,product
from math import comb,gcd,prod
import json,sys
# Independently enumerate all unit residues and all subsets, verify the exact finite moment formula.
checks=0; bon=0; cases=0
for P in [(3,5),(3,5,7),(5,7,11),(3,5,7,11)]:
 Q=prod(P); units=[a for a in range(Q) if gcd(a,Q)==1]
 for B in [2,4,10,50,686]:
  for s in range(1,10):
   if gcd(B*s,Q)!=1: continue
   cases+=1
   hits=[sum((B*a+s)%l==0 for l in P) for a in units]
   for j in range(len(P)+1):
    for S in combinations(P,j):
     assert sum(all((B*a+s)%l==0 for l in S) for a in units)*prod(l-1 for l in S)==len(units); checks+=1
    assert sum(comb(r,j) for r in hits)==sum(len(units)//prod(l-1 for l in S) for S in combinations(P,j)); checks+=1
   assert sum((F(1,2)**r for r in hits),F(0))/len(units)==prod(1-F(1,2*(l-1)) for l in P); checks+=1
   for h in range(0,len(P)+1,2):
    assert all(F(1,2)**r<=sum((-F(1,2))**j*comb(r,j) for j in range(min(r,h)+1)) for r in hits);bon+=len(hits)
# Actual finite CRT class may force every successor to have >=4 distinct prime divisors; primality of the eventual p follows from Dirichlet, not this finite CRT test.
from sympy import primerange
W=360360; q=5; B=2*q**((q-1)//2); k=2*q; g=gcd(B,W); M=W//g
R=(-k//g*pow(B//g,-1,M))%M
ps=iter(primerange(19,400)); a=R; mod=M; cert=[]
for s in range(1,k):
 P=[]
 for _ in range(4):
  l=int(next(ps)); assert gcd(l,B*s*mod)==1
  b=(-s*pow(B,-1,l))%l; a+=mod*((b-a)*pow(mod,-1,l)%l); mod*=l; P.append(l)
 cert.append([s,P])
assert gcd(a,mod)==1 and (B*a+k)%W==0
for s,P in cert: assert all((B*a+s)%l==0 for l in P) and 2**len(P)>k+2-s
print(json.dumps(dict(cases=cases,crt_moment_checks=checks,bonferroni_pointwise_checks=bon,crt_successor_example={'q':q,'B':B,'k':k,'a':str(a),'modulus':str(mod),'offset_primes':cert},python=sys.version.split()[0]),sort_keys=True))
