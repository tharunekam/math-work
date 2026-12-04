"""Independent exact re-interpolation of the finite four-fiber catalogue."""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations,product
from math import prod,isqrt
import json

D=Path(__file__).resolve().parent
inp=json.loads((D/'single-fiber-catalog.json').read_text()); wanted=json.loads((D/'free-intercept-fibers.json').read_text())
from_zero=[]; free=[]; nt=nq=0
for r in inp['models']:
    abc=r['abc'];xs=sorted(set(r['x']));assert min(xs)>0
    y={x:isqrt(prod(a*x+1 for a in abc)) for x in xs};assert all(y[x]**2==prod(a*x+1 for a in abc) for x in xs)
    for trip in combinations(xs,3):
        p,q,t=trip
        for sig in product([1,-1],repeat=3):
            nt+=1; h,i,j=[s*y[x] for s,x in zip(sig,trip)]
            v=(F(i-1,q)-F(h-1,p))/(q-p);u=F(h-1,p)-v*p
            if v and 1+u*t+v*t*t==j:from_zero.append((abc,trip,sig))
    for four in combinations(xs,4):
        x,z,w,k=four
        for tail in product([1,-1],repeat=3):
            nq+=1; sig=(1,)+tail; h,i,j,l=[s*y[t] for s,t in zip(sig,four)]
            v=(F(j-i,w-z)-F(i-h,z-x))/(w-x);u=F(i-h,z-x)-v*(x+z);n=h-u*x-v*x*x
            if v and n+u*k+v*k*k==l:free.append({'abc':abc,'x':list(four),'signs':list(sig),'n':str(n),'u':str(u),'v':str(v)})
assert not from_zero and not inp['fibers'] and nt==inp['signed_triples']==3840
assert free==wanted['fibers'] and len(free)==9 and nq==wanted['signed_quadruples']==816
print({'valid_curves':len(inp['models']),'signed_triples':nt,'signed_quadruples':nq,'four_mark_fibers':len(free)})
