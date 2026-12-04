"""Arithmetic of the ternary semistable model and the finite 2-primary specialization."""
import itertools
import json
import math
from pathlib import Path

F=[27,16,0,-50,0,16,3] # D/3 in ascending coefficients
D=[3*c for c in F]


def shift(c,a):
    return [sum(v*math.comb(i,k)*a**(i-k) for i,v in enumerate(c) if i>=k) for k in range(len(c))]


def value(c,a):
    return sum(v*a**i for i,v in enumerate(c))


nodes={}
for a in (-1,1):
    co=shift(F,a)
    assert co[0]%9==3 and co[1]%3==0 and co[2]%3==a%3
    nodes[a]={"constant":co[0],"linear":co[1],"quadratic":co[2],"conic":[1,a%3]}
assert [c%3 for c in F]==[0,1,0,1,0,1,0]
assert [c%3 for c in F[::-1]][:2]==[0,1]
points=[(-1,12),(1,6),(-2,15)]
reduction=[]
for t,z in points:
    assert z*z==value(D,t) and z%3==0
    r=1 if t%3==1 else -1
    assert (t-r)%3==0
    reduction.append([r,0,(z//3)%3])
assert reduction==[[-1,0,1],[1,0,2],[1,0,2]]
# f(s)=(s-v)/(s+v); its two projective values at s=0 and s=infinity.
for v in (1,2):
    v0=(-v)*pow(v,-1,3)%3
    vinf=1
    assert v0*pow(vinf,-1,3)%3==2
# Kernel of the specialization on the four generator coefficients mod 4.
def loc_general(m):
    return (m[0]%4,(m[1]+m[2])%4)
admitted=[v for v in itertools.product(range(4),repeat=4) if loc_general(v)==(0,0)]
assert len(admitted)==16
mask8=[v for v in admitted if v[1]%2==v[2]%2==1]
assert len(mask8)==8
raw=(Path(__file__).resolve().parent.parent/"ratio3/local.txt").read_text().splitlines()
p3=next(json.loads(l[6:]) for l in raw if l.startswith("PLACE [3,"))
degrees=[e*f for e,f in p3[1]]
assert sorted(degrees)==[1,1,2,2]
torsion=1+math.comb(degrees.count(1),2)+degrees.count(2)
assert torsion==4
print(json.dumps({"node_coefficients":nodes,"generator_specializations_exceptional":reduction,
                  "two_torsion_order":torsion,"two_primary_quotient_invariants":[4,4],
                  "admitted_mod4":len(admitted),"mask8_admitted":mask8},indent=2))
