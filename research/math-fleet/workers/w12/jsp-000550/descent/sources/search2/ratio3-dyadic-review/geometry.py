"""Exact local critical-point thicknesses in the unramified quadratic extension at two."""
import itertools
import json
from math import gcd

MOD=1<<20
D=[81,48,0,-150,0,48,9]
G=[i*D[i]//6 for i in range(1,7)] # D'/6


def add(a,b):
    return tuple((x+y)%MOD for x,y in zip(a,b))


def mul(a,b):
    x,y=a
    z,w=b
    return ((x*z-y*w)%MOD,(x*w+y*z-y*w)%MOD)


def evalpoly(poly,a):
    result=(0,0)
    for c in reversed(poly):
        result=add(mul(result,a),(c,0))
    return result


def valuation(x):
    return 20 if x==0 else (x&-x).bit_length()-1


nodes=[]
for root in ((1,0),(0,1),(1,1)):
    assert evalpoly([1,0,0,1],root)[0]%2==0 and evalpoly([1,0,0,1],root)[1]%2==0
    z=root
    for h in range(1,20):
        vals=[add(z,(a<<h,b<<h)) for a,b in itertools.product(range(2),repeat=2)]
        choices=[v for v in vals if all(c%(1<<(h+1))==0 for c in evalpoly(G,v))]
        assert len(choices)==1
        z=choices[0]
    assert all(v%4==0 for v in evalpoly([1,0,0,1],z))
    Dz=evalpoly(D,z)
    thick=min(valuation(c) for c in Dz)-2
    nodes.append([root,z,Dz,thick])
assert [n[-1] for n in nodes]==[8,2,2]
# Choose cycles e1-e2, e2-e3 of the theta graph with edge lengths 8,2,2.
gram=[[10,-2],[-2,4]]
smith1=gcd(*[x for row in gram for x in row])
smith2=(gram[0][0]*gram[1][1]-gram[0][1]*gram[1][0])//smith1
assert [smith1,smith2]==[2,18]
# Ratios of gluing parameters: one rational node and two interchanged nodes.
# Fix the first gluing parameter by scaling; conjugation exchanges the remaining two.
f4units=[(1,0),(0,1),(1,1)]
conj=lambda x:tuple(v%2 for v in mul(x,x))
fixed_gluing=[(a,b) for a in f4units for b in f4units if conj(a)==b and conj(b)==a]
assert len(fixed_gluing)==3
print(json.dumps({"unramified_integer_power_basis":"a^2+a+1=0","precision_bits":20,
                  "residue_critical_value_thickness":nodes,"cycle_pairing":gram,
                  "component_smith":[smith1,smith2],"torus_F2_order":3,
                  "reduction_exponent_divisor":54,"formal_level_for_108J":2},indent=2))
