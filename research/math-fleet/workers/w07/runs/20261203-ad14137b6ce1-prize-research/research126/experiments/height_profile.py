"""Largest S-unit-vertex clique containing a pair above each primitive height.

Scaling one endpoint to 1 makes the normalized pair height numerator+denominator
of its other endpoint. The complete graph includes anchors 0 and 1.
"""
from unit_cliques import abc_triples, graph, cliques
from fractions import Fraction
from itertools import combinations
from time import monotonic
import json, sys

def profile(power,primes):
    tri=abc_triples(primes,10**power)
    hs=sorted({h for a,b,c in tri for h in (Fraction(a,b),Fraction(b,a))})
    vs,adj=graph(primes,hs,Fraction(0))
    print(json.dumps(dict(countABC=len(tri),V=len(vs),scope=power,primes=primes)),flush=True)
    answers={h:(0,[]) for h in (2,10,100,1000,10**4,10**5,10**6,10**7,10**8)}
    all_done=True
    for j,x in enumerate(vs):
        if x <= 1:continue # reciprocal representative by scaling both endpoints
        height=x.numerator+x.denominator
        ks=[k for k in answers if height>=k]
        ids=[i for i in range(len(vs)) if adj[j]>>i&1]
        if not ks or len(ids)+1<=min(answers[k][0] for k in ks):continue
        nb=[vs[i] for i in ids]
        nad=[sum(1<<t for t,k in enumerate(ids) if adj[i]>>k&1) for i in ids]
        arr,done,_=cliques(nb,nad,8)
        all_done &= done
        arr=sorted(arr+[x])
        for k in ks:
            if len(arr)>answers[k][0]:answers[k]=(len(arr),arr)
    for k,(n,vs) in answers.items():
        print(json.dumps(dict(minH=k,n=n,completeWithinABCSet=all_done,A=[str(x) for x in vs])),flush=True)
if __name__=="__main__":
    profile(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))))
