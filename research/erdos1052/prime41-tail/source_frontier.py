"""Enumerate the over-approximation of ordinary primes closed under mandatory successors."""
from bisect import insort
from heapq import heappop, heappush
from sympy import isprime, factorint, n_order
from pathlib import Path
from collections import Counter
import sys,json
limit=int(sys.argv[1])
here=Path(__file__).parent
excluded={d for d,c in json.loads((here/'exponent_rows.json').read_text())}
excluded.update(d for d,c in json.loads((here/'extended_rows.json').read_text()))
anchors=[1303,3301,3361,8191]
choices=anchors.copy()
accepted=set(anchors)
sources=[]
layers=[]
while True:
    form=set()
    for t in choices:
        for x in [1,*sorted(form)]:
            if x>(limit+1)//(2*t):break
            form.add(t*x)
    form.add(1)
    candidates=set()
    for f in form:
        k=2*f
        while k<=limit+1:
            c=k
            while c<=limit+1:
                if c>18129:candidates.add(c-1)
                c*=41
            k*=2
    fresh={p for p in candidates if isprime(p)}-accepted
    layers.append([len(candidates),len(fresh)])
    if not fresh:break
    accepted.update(fresh)
    choices=sorted(accepted)
for q in sorted(accepted-set(anchors)):
    a2=q-1
    k=0
    while a2%2==0:
        a2//=2;k+=1
    binary=False; repeated=False; order=None
    if k>=2:
        m=int(n_order(2,q))
        if m%8==4:
            d=m//4; primes=factorint(d)
            if not any(p<443 or p%8 not in (1,3) for p in primes) and all(d%e for e in excluded):
                binary=True;order=m
    if k>=21:
        w=int(n_order(41,q))
        repeated=w%(2**21)==0
    if binary or repeated:sources.append([q,binary,repeated,order])
print(json.dumps({'cutoff':limit,'layers':layers,'size':len(accepted)-len(anchors),
                  'possible_exceptional_sources':sources,'least':sources[:1]},separators=(',',':')))
