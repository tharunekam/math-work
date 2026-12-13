"""Check exact chord identity and pair-dependent triple valuation budget on complete palettes."""
from itertools import combinations, product
from collections import defaultdict
from math import prod, gcd
import json, importlib.util, pathlib

P=pathlib.Path(__file__).parent
def load(name,path):
    s=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
C=load('centers',P/'center-independent.py')
R=load('recover',P/('recovered-replay.py' if (P/'recovered-replay.py').exists() else 'replay.py'))
nm=C.nm; xy=C.xy; cj=C.cj; gp=C.gp; det=C.det; minus=C.minus; dist=C.dist

def val(n,p):
    assert n>0;v=0
    while n%p==0:n//=p;v+=1
    return v

def gval(z,p):
    assert z!=(0,0);e=0;P=nm(p)
    while True:
        a,b=xy(z,cj(p))
        if a%P or b%P:return e
        z=(a//P,b//P);e+=1

def test(A,B,pool):
    # Each endpoint is (physical coordinate, exact valuation tag).
    assert len(A)==len(B) and len({x[0] for x in A+B})==2*len(A)
    ps=list(map(nm,pool));palette=set();tri=active=active_prime=sharp=distinct_tag=0;maxfib=0;maxD=1;maxex=0
    for X,Y in [(A,B),(B,A)]:
        for z,ztag in X:
            F=defaultdict(list)
            for w,wtag in Y:
                L=dist(z,w);assert L>0;F[L].append((w,wtag));palette.add(L)
            maxfib=max(maxfib,max(map(len,F.values())))
            for L,group in F.items():
                if len(group)<3:continue
                for trip in combinations(group,3):
                    W=[w for w,t in trip];T=[t for w,t in trip];D=abs(det(minus(W[1],W[0]),minus(W[2],W[0])));assert D>0
                    assert 4*L*D*D==prod(dist(a,b) for a,b in combinations(W,2))
                    budget=1;ex=0
                    for i,p in enumerate(ps):
                        e=max(0,min(t[i][0] for t in T)-ztag[i][0],min(t[i][1] for t in T)-ztag[i][1]);maxex=max(maxex,e)
                        if not e:continue
                        ell=val(L,p);budget*=p**(ell+3*e);active_prime+=1;ex+=1
                        for a,b in combinations(W,2):assert val(dist(a,b),p)>=ell+2*e
                    assert D%(2*budget)==0
                    tri+=1;active+=bool(ex);sharp+=bool(ex) and D==2*budget;distinct_tag+=len(set(T))>1;maxD=max(maxD,budget)
    return dict(n=len(A),K=len(palette),triples=tri,active_triples=active,active_prime_checks=active_prime,sharp=sharp,distinct_tag_triples=distinct_tag,maxfiber=maxfib,max_budget=maxD,max_excess=maxex)

def recovered(idx,d,h,control):
    pool=R.POOLS[idx];A=[];B=[]
    for _,group in sorted(R.mask(pool,d,h).items()):
        for i,(tag,z,par) in enumerate(group):
            color=(i>=len(group)//2) if control else par
            for u in range(1,h+1):(B if color else A).append(((u*z[0],u*z[1]),tag))
    return A,B,pool

def complexmask(idx,d,mode,control):
    pool=C.POOLS[idx];A,B=C.mask(pool,d,mode,control);return [(z,t) for z,t,u,g in A],[(z,t) for z,t,u,g in B],pool

def disk(spec,R):
    pool=[p for p,e,f in spec];k=(1,0)
    for p,e,f in spec:k=xy(k,xy(gp(p,e),gp(cj(p),f)))
    def tag(z):return tuple((gval(z,p),gval(z,cj(p))) for p in pool)
    U=[(x,y) for x,y in product(range(-R,R+1),repeat=2) if 0<x*x+y*y<=R*R]
    B=[xy(k,u) for u in U];Bset=set(B);A=[]
    # Choose balanced wedge pins; every denominator prime is primitive at the pin.
    for h in sorted(((x,y) for x,y in product(range(1,5*R+1),repeat=2)),key=lambda z:(nm(z),z)):
        if h in Bset:continue
        t=tag(h)
        if any((e and a) or (f and b) for (_,e,f),(a,b) in zip(spec,t)):continue
        A.append(h)
        if len(A)==len(B):break
    assert len(A)==len(B)
    return [(z,tag(z)) for z in A],[(w,tag(w)) for w in B],pool

if __name__=='__main__':
    rows=[]
    for i,d,h in R.CASES:
        for c in (False,True):rows.append(dict(family='recovered',i=i,d=d,h=h,control=c,**test(*recovered(i,d,h,c))))
    for i,d,m in C.CASES:
        for c in (False,True):rows.append(dict(family='complex',i=i,d=d,m=m,control=c,**test(*complexmask(i,d,m,c))))
    for spec,r in [([((2,1),1,0)],8),([((2,1),2,0)],12),([((2,1),2,1)],12),([((2,1),2,2)],8),([((2,1),1,0),((3,2),0,1)],12),([((2,1),1,0),((10,1),0,1)],12)]:
        rows.append(dict(family='disk',spec=spec,r=r,**test(*disk(spec,r))))
    print(json.dumps(rows,separators=(',',':')))
