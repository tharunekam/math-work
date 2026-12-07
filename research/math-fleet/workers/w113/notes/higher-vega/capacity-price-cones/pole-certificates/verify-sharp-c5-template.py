"""Exact finite controls for the sharp pentagon stability calculations."""
from contextlib import redirect_stdout
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pathlib import Path
import io
import json
import runpy

here = Path(__file__).resolve().parent
with redirect_stdout(io.StringIO()):
    endpoint = runpy.run_path(str(here/'verify-andrasfai-stability-examples.py'))['minimum_interval']
endpoint.__globals__['hi'] = F(1,1000)
edges = [(i,j) for i,j in combinations(range(5),2) if j-i in (1,4)]
def audit(direction,linear,quadratic,known):
    return endpoint([(F(1,5),F(x)) for x in direction],edges,(F(1,50),linear,quadratic),known)
down = audit([-4,1,1,1,1],-F(3,10),-F(2),(0,10))
up = audit([8,3,-7,-7,3],-F(9,10),-F(18),(2,18))
assert F(4)/F(3,10)==F(40,3) and F(8)/F(9,10)==F(80,9)
coef=[F(0)]*5
for i,j,m in [(0,2,F(1,3)),(0,3,F(1,3)),(1,4,F(1,9)),(4,1,F(1,9))]:
    assert (i-j)%5 in (2,3)
    coef[i]+=2*m
    coef[j]+=m
assert coef==[F(4,3)]+[F(1,3)]*4
assert F(8,9)*(10+8000*F(1,10000))<=F(40,3)

def plane(q):
    pts=[(1,x,y) for x in range(q) for y in range(q)]+[(0,1,y) for y in range(q)]+[(0,0,1)]
    n=len(pts)
    assert n==q*q+q+1
    rows=[sum(1<<j for j,(a,b,c) in enumerate(pts) if (a*x+b*y+c*z)%q==0) for x,y,z in pts]
    assert all(r.bit_count()==q+1 for r in rows)
    assert all(sum((r>>i)&1 for r in rows)==q+1 for i in range(n))
    assert all((r&s).bit_count()==1 for r,s in combinations(rows,2))
    return {'prime':q,'order':n,'row_pairs':n*(n-1)//2}
planes=[plane(q) for q in [2,3,5,7,11,13,17,19]]
q=1000003
assert all(q%i for i in range(2,isqrt(q)+1))
n=q*q+q+1
d=F(q+1,n)
mu=F(isqrt(q)+1,n)
ratio=(d/5-10*mu)/(d/50+mu/5)
assert ratio>F(47,5)
print(json.dumps({'mass_examples':[down,up],'optimal_first_order_down':'40/3',
 'optimal_first_order_up':'80/9','optimal_first_order_edit':10,
 'projective_plane_gram_controls':planes,'numerical_prime':q,
 'rigorous_min_edit_to_gap_ratio_at_numerical_prime':str(ratio)},indent=2))
