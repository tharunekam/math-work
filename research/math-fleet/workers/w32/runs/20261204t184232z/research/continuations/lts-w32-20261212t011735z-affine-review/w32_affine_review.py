"""Independent replay of shared affine norm identities and complete diagonal masks.
All counts are exact; no floating point or sampling. Python 3 + sympy for prime search.
"""
from itertools import product
from math import prod, lcm, gcd
from collections import Counter
from sympy import isprime
import json

PATTERNS = [(0,1,2,3,4),(0,2,3,4,6),(0,1,3,4,6,7),
            (0,2,3,4,5,8),(0,2,3,5,6,8),(0,3,4,5,6,9),
            (0,2,3,4,5,6,8),tuple(range(8)),tuple(range(9))]
DIRECTIONS=((1,0),(0,1),(-1,0),(0,-1))

def affine_primes(offsets):
    # Common difference makes small-prime obstructions disappear.
    t=4*prod(p for p in (3,5,7) if p<=len(offsets))
    for q in range(5,500000,4):
        ps=[q+t*a for a in offsets]
        if all(isprime(p) for p in ps): return q,t,ps
    raise RuntimeError(offsets)

def dot(u,v): return u[0]*v[0]+u[1]*v[1]

def kernel(offsets):
    d=lcm(*(abs(a-b) for a in offsets for b in offsets if a!=b))
    return [[0 if a==b else d//(b-a) for b in offsets] for a in offsets]

def signature(word, k):
    # Coefficient of 1/(z+a_i) in norm rational function, divided by 2/d.
    return tuple(sum(k[i][j]*dot(u,v) for j,v in enumerate(word)) for i,u in enumerate(word))

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c

def polynomial_weights(offsets):
    ws=[]
    for i in range(len(offsets)):
        w=[1]
        for j,a in enumerate(offsets):
            if j!=i: w=mul(w,[a,1])
        ws.append(w)
    return ws

def norm_poly(word,ws):
    x=[sum(w[j]*u[0] for w,u in zip(ws,word)) for j in range(len(ws))]
    y=[sum(w[j]*u[1] for w,u in zip(ws,word)) for j in range(len(ws))]
    return tuple(a+b for a,b in zip(mul(x,x),mul(y,y)))

def points(ws, color):
    return [(sum(w*b for w,b in zip(ws,bits)),
             sum(w*(b if color==0 else 1-b) for w,b in zip(ws,bits)))
            for bits in product((0,1),repeat=len(ws))]

def run(offsets):
    g=len(offsets); q,t,ps=affine_primes(offsets); Q=prod(ps); ws=[Q//p for p in ps]
    k=kernel(offsets); pw=polynomial_weights(offsets)
    sig_count=Counter(); norm_count=Counter(); sym_to_actual={}; poly_by_sig={}; sig_by_poly={}
    # D4 invariant: rotate first direction to (1,0), reflect if first non-real is negative imaginary.
    # Full words have factor 4 or 8; accumulate exact counts.
    for tail in product(DIRECTIONS,repeat=g-1):
        word=(DIRECTIONS[0],)+tail
        first=next((u for u in tail if u[1]),None)
        if first is not None and first[1]<0: continue
        mass=4 if first is None else 8
        s=signature(word,k)
        x=sum(w*u[0] for w,u in zip(ws,word)); y=sum(w*u[1] for w,u in zip(ws,word)); d=x*x+y*y
        sig_count[s]+=mass;norm_count[d]+=mass
        if s in sym_to_actual: assert sym_to_actual[s]==d
        else: sym_to_actual[s]=d
        # Independent polynomial cross-check for all words through g=7; for larger g
        # check exact complete numerical palette against independent endpoint loops.
        if g<=7:
            p=norm_poly(word,pw)
            assert poly_by_sig.setdefault(s,p)==p
            assert sig_by_poly.setdefault(p,s)==s
    A=points(ws,0);B=points(ws,1);n=2**g
    assert len(set(A))==len(set(B))==n and set(A).isdisjoint(B)
    actual=Counter((a-c)**2+(b-d)**2 for a,b in A for c,d in B)
    assert actual==norm_count and sum(actual.values())==n*n and sum(sig_count.values())==n*n
    return dict(offsets=offsets,q=q,t=t,primes=ps,n=n,edges=n*n,
                symbolic_palette=len(sig_count),actual_palette=len(actual),
                max_symbolic_fiber=max(sig_count.values()),max_actual_fiber=max(actual.values()),
                generic_d4_classes=(4**g+2*2**g)//8,
                symbolic_extra_mergers=(4**g+2*2**g)//8-len(sig_count),
                numerical_extra_mergers=len(sig_count)-len(actual),
                spectrum_gcd=gcd(*actual),coordinate_radius_over_period_upper=sum(1/p for p in ps),
                independent_polynomial_crosscheck=g<=7)

if __name__=='__main__':
    print(json.dumps([run(a) for a in PATTERNS],indent=2))
