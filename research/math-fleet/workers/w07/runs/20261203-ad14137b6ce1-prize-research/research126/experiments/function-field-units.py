"""Exact nonconstant S-unit search over Q(t), finite rational S roots plus infinity.

Assume the configuration contains 0 and has a nonconstant ratio between
nonzero vertices. Normalize one base vertex to 1. No bound on coefficients.
"""
from fractions import Fraction as F
from itertools import product,combinations
from math import prod
from functools import lru_cache
from time import monotonic
import sys,json

def polys(roots,D):
    zero=(0,)*len(roots);pol={zero:(1,)}
    for i in range(len(roots)):
        for e,a in list(pol.items()):
            b=list(a);v=list(e)
            for _ in range(D-sum(e)):
                b=[-roots[i]*b[0]]+[b[j-1]-roots[i]*b[j] for j in range(1,len(b))]+[b[-1]]
                v[i]+=1;pol[tuple(v)]=tuple(b)
    return pol
def phi(P,r):
    b=0
    for a in reversed(P):b=b*r+a
    return b
def normalized(raw):
    v=list(raw)
    while v and v[-1]==0:v.pop()
    return tuple(F(x,v[-1]) for x in v) if v else None
def census(roots):
    k=len(roots);D=k-1;pol=polys(roots,D)
    shapes=set(pol.values());seq=[]
    for e,p in pol.items():
        mask=sum(1<<j for j,x in enumerate(e) if x)
        vals=[phi(p,r) for r in roots]
        seq.append((e,p,mask,vals))
    H={}
    for e,p,m,pval in seq:
        for f,q,n,qval in seq:
            if m&n or not (m|n):continue
            opts={-F(qval[j],pval[j]) for j in range(k) if not ((m|n)>>j&1)}
            if len(p)==len(q):opts.add(F(-1))
            for c in opts:
                # Test cP+Q up to scale as an S-polynomial.
                raw=[(p[j]*c.numerator if j<len(p) else 0)+(q[j]*c.denominator if j<len(q) else 0) for j in range(max(len(p),len(q)))]
                if normalized(raw) in shapes:
                    exp=tuple(a-b for a,b in zip(e,f))
                    H.setdefault(exp,set()).add(c)
    return H
def masks(roots,H,chosen):
    k=len(roots);zero=(0,)*k
    constants={a/b for cs in H.values() for a in cs for b in cs}
    vs=[(zero,c) for c in sorted(constants) if c>0]
    for exp,cs in H.items():
        sign=prod((-1 if chosen<r else 1)**abs(x) for x,r in zip(exp,roots))
        vs.extend((exp,c) for c in sorted(cs) if sign*c>0)
    assert (zero,F(1)) in vs
    N=len(vs);adj=[0]*N
    for i,(e,c) in enumerate(vs):
        for j in range(i):
            f,b=vs[j];g=tuple(x-y for x,y in zip(e,f))
            if (g==zero and c+b!=0) or (g!=zero and c/b in H.get(g,())):
                adj[i]|=1<<j;adj[j]|=1<<i
    return vs,adj
def color_max(vs,adj,tl):
    # Require one nonconstant vertex, and then run a full maximum search.
    best=[];limit=monotonic()+tl;calls=0
    def expand(ar,pm):
        nonlocal calls,best
        calls+=1
        if calls%1024==0 and monotonic()>limit:raise TimeoutError
        if len(ar)>len(best):best=ar[:]
        nodes=[];colors=[];c=0;rem=pm
        while rem:
            c+=1;avail=rem
            while avail:
                bit=avail&-avail;i=bit.bit_length()-1;rem^=bit;avail^=bit
                avail&=~adj[i];nodes.append(i);colors.append(c)
        for i,b in zip(reversed(nodes),reversed(colors)):
            if len(ar)+b<=len(best):return
            expand(ar+[i],pm&adj[i]);pm^=1<<i
    try:
        seen=0
        for i,(e,c) in enumerate(vs):
            if any(e):
                if 1+(adj[i]&~seen).bit_count()>len(best): expand([i],adj[i]&~seen)
                seen|=1<<i
        return best,True,calls
    except TimeoutError:
        return best,False,calls
def main(roots):
    H=census(roots);print(json.dumps(dict(roots=roots,exponents=len(H),Hsize=sum(map(len,H.values())))),flush=True)
    xs=[F(roots[0]-1)]+[(F(a)+b)/2 for a,b in zip(roots,roots[1:])]+[F(roots[-1]+1)]
    for x in xs:
        vs,adj=masks(roots,H,x)
        ar,done,calls=color_max(vs,adj,20)
        ar=sorted(ar);assert ar and all(adj[i]>>j&1 for i,j in combinations(ar,2))
        print(json.dumps(dict(t=str(x),n=len(ar)+1,graph=len(vs),complete=done,calls=calls,nonzeroWitness=[[vs[i][0],str(vs[i][1])] for i in ar])),flush=True)
if __name__=='__main__':main(tuple(map(int,sys.argv[1].split(','))))
