# Original generation-27 inventory routine (verify27.py, first section).
from collections import Counter
from fractions import Fraction as Q
from math import gcd, lcm, prod
from sympy import factorint
import json
proved={2}
def certify(p):
    if p in proved:return
    fac={int(q):int(e) for q,e in factorint(p-1).items()}
    assert all(1<q<p and e>0 for q,e in fac.items())
    assert prod(q**e for q,e in fac.items())==p-1
    for q in fac:certify(q)
    for a in range(2,p):
        if pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q in fac):break
    else:raise AssertionError(p)
    proved.add(p)
f=[0,1]
for _ in range(180):f.append(f[-1]+f[-2])
ps=set()
for d in range(1,181):
    g=gcd(f[d],f[d+1]-1)
    fac={int(q):int(e) for q,e in factorint(g).items()}
    assert prod(q**e for q,e in fac.items())==g
    for p in fac:certify(p)
    ps.update(fac)
ps.discard(2)
assert len(ps)==123 and len(proved)==148
F={}
for p in ps:
    a,b=0,1;vals=[]
    for _ in range(180):
        vals.append(a);a,b=b,(a+b)%p
        if (a,b)==(0,1):break
    else:raise AssertionError(p)
    assert len(vals)%2==0
    F[p]=vals
