"""Exact modular fourth-energy checks with positive and negative zero masses."""
from collections import Counter
from fractions import Fraction
from math import isqrt

def test(p,u,v):
    cubes={x**3%p for x in range(1,p)}
    weights={x:v for x in cubes};weights[0]=u
    total=sum(weights.values())
    if total==0:return False
    delta=Counter()
    for x,wx in weights.items():
        for y,wy in weights.items():delta[(x-y)%p]+=wx*wy
    energy=Fraction(p*sum(w*w for w in delta.values()),total**4)-1
    # c >= 14/3, c^(1/4) < 2. Round sqrt(p) upwards.
    lower=Fraction(14*(p-1),3*(isqrt(p)+3)**4)
    assert energy>=lower
    return True

if __name__=='__main__':
    count=0
    for p in (7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,181,193,199):
        for u in range(-10,15):
            for v in (1,2,4):count+=test(p,u,v)
    print(count,'exact signed cubic residue fourth energies checked')
