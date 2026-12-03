"""Search sign subsets in exact Gaussian conjugation cubes, and greedy generators."""
from gaussian_cube import gmul,gen,Z
from functools import lru_cache
from itertools import combinations,product
from math import gcd,prod
from random import Random
from sympy import isprime,factorint
import json
@lru_cache(175000)
def facs(n):
    factor=factorint(abs(n))
    assert prod(p**e for p,e in factor.items())==abs(n) and all(isprime(p) for p in factor)
    return frozenset(factor)
def cube(z):
    d=len(z);n=1<<(d-1);full=(1<<d)-1
    part={(0,0):(1,0)}
    for j,(a,b) in enumerate(z):
        bit=1<<j
        for (mask,e),v in list(part.items()):
            part[mask|bit,e]=gmul(v,(a,-b));part[mask|bit,e|bit]=gmul(v,(a,b))
    traces=[part[full,e][0] for e in range(n)]
    if 0 in traces or len(set(map(abs,traces)))<n:return None,None
    edges=[]
    for e in range(n):
        row=[]
        for f in range(e):
            diff=e^f;match=full^diff
            u=part[diff,e&diff];w=part[match,e&match]
            coord=int(traces[e]*traces[f]<0)
            a=u[coord];b=w[coord]
            assert abs(traces[e])+abs(traces[f])==2*abs(a*b)
            row.append(facs(a)|facs(b)|{2})
        edges.append(row)
    return traces,edges
def support(edges,idx):
    out=set()
    for a,b in combinations(sorted(idx),2):out.update(edges[b][a])
    return out
def code_search(z,seed):
    rand=Random(seed);d=len(z);n=1<<(d-1);tr,edges=cube(z)
    if not tr:return
    ans={}
    def check(vs,kind):
        vs=sorted(vs)
        if len(vs)<3:return
        s=support(edges,vs);v=len(s);m=len(vs)
        if v<ans.get(m,(1e9,))[0]: ans[m]=(v,kind,vs)
    for w in range(d):check([e for e in range(n) if e.bit_count()==w],"constant-weight")
    check([e for e in range(n) if e.bit_count()%2==0],"even parity")
    check([e for e in range(n) if tr[e]>0],"common trace sign")
    for k in range(2,d-1):
        for tt in range(1 if k>=8 else 240):
            span={0}; basis=[]
            while len(span)<1<<k:
                if tt<8:
                    choices=[1<<i for i in range(d-1) if 1<<i not in span]
                    g=rand.choice(choices)
                else: g=rand.randrange(1,n)
                if g in span:continue
                basis.append(g);span.update([x^g for x in span])
            shift=rand.randrange(n)
            check([x^shift for x in span],"linear-coset")
    for m,(s,what,idx) in sorted(ans.items()):
        print(json.dumps(dict(test="subsets",bases=z,d=d,n=m,s=s,family=what,indices=idx)),flush=True)
def greedy(max_d):
    choices=[(a,b) for a in range(2,19) for b in range(1,a) if isprime(a*a+b*b)]
    z=[(2,1),(3,2)]
    for d in range(3,max_d+1):
        best=10**9; w=None; oldnorms={a*a+b*b for a,b in z}
        for a,b in choices:
            if a*a+b*b in oldnorms:continue
            _,edges=cube(z+[(a,b)])
            if not edges:continue
            s=len(support(edges,range(len(edges))))
            if s<best:best=s;w=(a,b)
        if w is None:break
        z.append(w)
        print(json.dumps(dict(test="greedy bases",d=d,n=1<<(d-1),s=best,bases=z)),flush=True)
if __name__=="__main__":
    for d in (7,8,9,10):
        code_search(Z[:d],20261203+d)
    greedy(8)
