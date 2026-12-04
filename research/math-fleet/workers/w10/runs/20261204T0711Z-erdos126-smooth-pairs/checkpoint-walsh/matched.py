"""Identify a nonconstant, three-stage dyadic lift inside the existing primitive eight-point examples."""
from pathlib import Path
from fractions import Fraction
from itertools import combinations
from math import gcd,lcm
import json
from functools import cache
p=Path(__file__).resolve().parent

@cache
def pf(n):
    divisors = {}
    q = 2
    while q*q <= n:
        if n%q == 0:
            e = 0
            while n%q == 0:
                n //= q
                e += 1
            divisors[q] = e
        q = 3 if q==2 else q+2
    if n>1:
        divisors[n] = 1
    return divisors

def pairings(A):
 if not A:yield [];return
 x=A[0]
 for i,y in enumerate(A[1:],1):
    for rest in pairings(A[1:i]+A[i+1:]):yield [(x,y)]+rest

def tree(vals,y):
 # Work with twice the actual midpoints at each recursive level. Scaling by powers of 2 is immaterial.
 if len(vals)==1:return []
 for matching in pairings(vals):
    centers=[a+b for a,b in matching]
    if len(set(centers))!=len(centers)or any(max(pf(a+b),default=1)>y for a,b in combinations(centers,2)):continue
    rest=tree(centers,y)
    if rest is not None:
        return [dict(vertices=vals,matching=matching,twice_centers=centers,twice_radii=[b-a for a,b in matching])]+rest
 return None

def costtree(A,y):
 if len(A)==1:yield [],set();return
 for matching in pairings(A):
    centers=[x+z for x,z in matching]
    if len(set(centers))<len(centers):continue
    debt={p for a,b in combinations(centers,2)for p in pf(a+b)if p>y}
    for tree,extra in costtree(centers,y):
      yield [dict(vertices=A,matching=matching,twice_centers=centers,twice_radii=[b-a for a,b in matching])]+tree,debt|extra

def fano(A):
 m=len(A);num=[sum(((-1)**((i&alpha).bit_count()))*a for i,a in enumerate(A))for alpha in range(m)];out={}
 for h in range(1,m):
    cs=[a for a in range(m)if not ((a&h).bit_count()%2)]
    values=[]
    for x in range(m):
      if (x^h)<x:continue
      t=sum(((-1)**((a&x).bit_count()))*num[a]for a in cs)
      assert 2*t==m*(A[x]+A[x^h]);values.append(dict(edge=[x,x^h],sum=A[x]+A[x^h],factors=pf(A[x]+A[x^h])))
    out[h]=dict(surviving_characters=cs,edges=values)
 return dict(walsh_coefficients_numerators=num,common_denominator=m,directions=out)
y=37;result=[]
for row in json.loads((p/'eight_inputs.json').read_text())['examples']:
 i=row['seed_index'];B=row['vertices'];t=tree(B,y)
 result.append(dict(seed_index=i,primitive_eight=B,midpoint_tree=t))
costs=[(len(v),sorted(v),i,t)for i,r in enumerate(result)for t,v in costtree(r['primitive_eight'],y)];n,palette,i,t=min(costs,key=lambda c:(c[0],max(c[1],default=1),c[1]));best=result[i];best=dict(best,minimum_extra_prime_count=n,chosen_auxiliary_primes=palette,dyadic_tree_with_auxiliary_primes=t);best=dict(best,explicit_faces=fano(best['primitive_eight']))
out=dict(test_seeds=len(result),verified_iterative_midpoint_trees=sum(r['midpoint_tree'] is not None for r in result),chosen=best)
(p/'matched.json').write_text(json.dumps(out,indent=2)+'\n')
print(out['test_seeds'],out['verified_iterative_midpoint_trees'],best['primitive_eight'],best['midpoint_tree'])
