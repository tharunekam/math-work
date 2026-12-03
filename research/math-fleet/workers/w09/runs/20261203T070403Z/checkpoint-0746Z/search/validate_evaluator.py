#!/usr/bin/env python3
"""Validate the dynamic program against independent direct symbolic expansion."""
import json
import random
from pathlib import Path
import sympy as sp
from exact_coefficients import evaluate


def expansion(levels):
    n=sum(levels)
    z=sp.symbols(f'z0:{len(levels)}')
    a=[]
    for j,size in enumerate(levels):
        a.extend([sp.Poly(sum(z[:j+1]),*z,domain=sp.ZZ)]*size)
    one=sp.Poly(1,*z,domain=sp.ZZ)
    zero=sp.Poly(0,*z,domain=sp.ZZ)
    left=sum((v**n for v in a),zero)**(2*n-2)
    right=one
    for i,v in enumerate(a):
        other=one
        for j,w in enumerate(a):
            if i!=j:other*=w*w
        right*=v**(2*n-2)+other
    return left,right


def compositions(total,parts):
    if parts==1:
        yield (total,)
    else:
        for a in range(total+1):
            for tail in compositions(total-a,parts-1):yield (a,)+tail


rng=random.Random(121687)
results=[]
for levels in [(1,1,1),(1,1,1,1),(1,2,2)]:
    n=sum(levels);degree=2*n*(n-1)
    left,right=expansion(levels)
    if n==3:
        profiles=list(compositions(degree,len(levels)))
    else:
        profiles=[(degree,)+(0,)*(len(levels)-1)]
        for _ in range(24):
            cuts=sorted(rng.sample(range(degree+len(levels)-1),len(levels)-1))
            cuts=[-1]+cuts+[degree+len(levels)-1]
            profiles.append(tuple(cuts[i+1]-cuts[i]-1 for i in range(len(levels))))
    for m in profiles:
        computed=evaluate(levels,m)
        assert computed['lhs_integer_coefficient']==int(left.coeff_monomial(m)),(levels,m,'lhs')
        assert computed['rhs_integer_coefficient']==int(right.coeff_monomial(m)),(levels,m,'rhs')
    result={'levels':levels,'profiles_compared':len(profiles),'passed':True}
    results.append(result)
    print(json.dumps(result),flush=True)
Path('validation-results.json').write_text(json.dumps(results,indent=2)+'\n')
