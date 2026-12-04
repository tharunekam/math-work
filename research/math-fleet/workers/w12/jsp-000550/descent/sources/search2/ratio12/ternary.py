"""Verify the two exceptional conics and the six coefficient classes for the ternary reduction."""
from fractions import Fraction
from math import comb
import itertools,json
from pathlib import Path

D=[1296,192,0,-600,0,192,9]
F=[n//3 for n in D]
def shift(p,t,j):
    return sum(c*comb(i,j)*t**(i-j) for i,c in enumerate(p) if i>=j)
for r in (-1,1):
    assert shift(F,r,0)%9==3 and shift(F,r,1)%3==0 and shift(F,r,2)%3==r%3
assert [c%3 for c in F]==[0,1,0,1,0,1,0] and F[-2]%3==1
pts=[(-1,39),(1,33),(-2,12),(2,60),(Fraction(-1,2),Fraction(285,8))]
images=[]
for t,z in pts:
    t,z=Fraction(t),Fraction(z)
    assert z*z==shift(D,t,0)
    r=t.numerator*pow(t.denominator,-1,3)%3
    q=z/3; v=q.numerator*pow(q.denominator,-1,3)%3
    images.append([v if v==1 else -1,0] if r==2 else [0,1 if v==2 else -1])
images.append([0,0])
assert images==[[1,0],[0,1],[0,-1],[-1,0],[0,-1],[0,0]]
parities=(20,11,3,97,99,0)
allowed={29:0,117:0}
for u in itertools.product(range(4),repeat=6):
    fake=0
    for i,c in enumerate(u):
        if c%2:fake^=parities[i]
    if fake not in allowed:continue
    if (u[0]-u[3])%4==0 and (u[1]-u[2]-u[4])%4==0:allowed[fake]+=1
assert set(allowed.values())=={32}
print(json.dumps({"local_2_primary_invariants":[4,4],"generator_images":images,
                  "admitted_mod4_by_root_mask":allowed},indent=2))
