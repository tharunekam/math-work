"""Project distance rank identities for the branching angular tree models."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import product
from math import comb
from pathlib import Path
import sympy as sp
from sympy.polys.rings import ring
from thirteen_tree_geometry import angular_coordinates,graph
import thirteen_path_binary as binclose

V=sp.symbols('x y z')
@lru_cache(None)
def getring(n):
    R,*G=ring(','.join(str(u) for u in V[:n]),sp.ZZ)
    return R,G
@lru_cache(None)
def powers(n,i,j):
    R,G=getring(n);u=G[i]
    return (sum(((-1)**(k//2)*comb(2*abs(j),k)*u**k for k in range(0,2*abs(j)+1,2)),R.zero),
            (1 if j>=0 else -1)*sum(((-1)**(k//2)*comb(2*abs(j),k)*u**k for k in range(1,2*abs(j)+1,2)),R.zero))
@lru_cache(None)
def trigpoly(poly):
    n=len(poly[0][0]);R,G=getring(n);v=R.zero
    bounds=tuple(max(abs(k[i]) for k,c in poly) for i in range(n))
    for k,c in poly:
        a,b=R.one,R.zero
        for i,j in enumerate(k):
            p,q=powers(n,i,j);a,b=a*p-b*q,a*q+b*p
        for i,j in enumerate(k):a*=(1+G[i]**2)**(bounds[i]-abs(j))
        v+=c*a
    return sp.Poly.from_dict(v.to_dict(),V[:n],domain=sp.ZZ)
def candidates():
    for line in Path(__file__).with_name('thirteen_tree_ranks.txt').read_text().splitlines():
        a,b,c,d=line.split()
        if a=='shape':
            J=tuple(map(int,b.strip(',').split(',')));k=int(d)
        elif len(J)>1:
            angles=tuple(map(int,b))
            raw=angular_coordinates(J,k,angles)
            ranks={(i,j):(int(d[2*(6*i+j-1)]),int(d[2*(6*i+j-1)+1])) for i in range(13) for j in range(1,7)}
            assert all(len(raw[t])==1 and next(iter(raw[t].values()))==1 and not any(next(iter(raw[t]))) for t,rs in ranks.items() if rs[0]==8)
            yield J,k,angles,ranks,raw

def model(ranks,raw):
    ids=defaultdict(list)
    for j,p in raw.items():ids[tuple(sorted(p.items()))].append(j)
    lower={p:max(ranks[j][0] for j in js) for p,js in ids.items()}
    upper={p:min(ranks[j][1] for j in js) for p,js in ids.items()}
    if any(lower[p]>upper[p] for p in ids):return None
    reprs={}
    for p in sorted(ids,key=lambda p:(len(p),p)):
        if lower[p]==upper[p] and lower[p] not in reprs:reprs[lower[p]]=dict(p)
    eqs=set()
    for p in ids:
        P=dict(p);rs=range(lower[p],upper[p]+1)
        if not all(r in reprs for r in rs):continue
        out=set()
        for r in rs:
            G=reprs[r];D={i:P.get(i,0)-G.get(i,0) for i in P.keys()|G.keys()}
            out.add(tuple(sorted((i,c) for i,c in D.items() if c)))
        if () not in out:eqs.add(tuple(sorted(out)))
    return sorted(eqs,key=lambda r:(len(r),sum(map(len,r)),r))
def unary(eqs):
    x=V[0];f=sp.Poly(0,x,domain=sp.QQ)
    for row in eqs:
        s=sp.Poly(1,x,domain=sp.QQ)
        for p in row:s*=trigpoly(p)
        f=f.gcd(s)
        if not binclose.possible(f,x):return []
    return [f.as_expr()]
def run():
    binclose.trigpoly=trigpoly
    C=Counter()
    for J,k,b,r,raw in candidates():
        eqs=model(r,raw);n=len(set(b))-1
        if eqs is None:C['incompatible exact equalities']+=1;continue
        if n==3:
            pairs={tuple(sorted(b[j] for j in U)) for t,U in graph(J,k)[3]
                   if len(U)==2 and r[t]==(3,3)}
            assert pairs in [{(1,1)},{(1,2)}]
            a,d=(2,0) if pairs=={(1,1)} else (1,1)
            compressed={}
            for t,poly in raw.items():
                v=Counter()
                for (i,j,h),c in poly.items():
                    u,w=i+a*h,j+d*h
                    if u<0 or (u==0 and w<0):u,w=-u,-w
                    v[u,w]+=c
                compressed[t]={j:c for j,c in v.items() if c}
            eqs=model(r,compressed)
            C['three reduced']+=1
            if eqs is None:C['incompatible after reduction']+=1;continue
        residual=unary(eqs) if n==1 else binclose.test(eqs)
        C[{1:'one',2:'two',3:'reduced projections'}[n]]+=1;C['residual']+=len(residual)
        if residual:print('residual',J,k,b,residual,flush=True)
    print(dict(C),flush=True)
    assert C=={'two':64,'residual':0,'three reduced':11,'reduced projections':10,'incompatible after reduction':1,'one':3}
if __name__=='__main__':run()
