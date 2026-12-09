#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
import json
import networkx as nx

def ceil_sqrt(x):
    assert x>=0
    z=isqrt(x.numerator//x.denominator)
    return z+(z*z<x)

def graph_rows(G):
    ns=[set(G.neighbors(v)) for v in range(len(G))]
    n=len(ns); g=list(map(len,ns)); L=[set() for _ in ns]
    for i,j in combinations(range(n),2):
        co=len(ns[i]&ns[j]); assert co<=1
        if co==0:L[i].add(j);L[j].add(i)
    return ns,g,L

def check(G,all_sets=False):
    ns,g,L=graph_rows(G); n=len(g);d=min(g);assert d>=2
    mu=F(sum(g),n);v=sum((x-mu)**2 for x in g);K=n-2-d*(d-2)
    assert K>=0 and all(g[i]-1+len(L[i])<=K for i in range(n))
    Ax=[sum(g[j]-mu for j in ns[i]) for i in range(n)]
    assert sum(Ax)==v and sum(x*x for x in Ax)<=K*v
    classes=[{i for i in range(n) if g[i]==d} for d in sorted(set(g))]
    sets=[set(i for i,b in enumerate(bits) if b) for bits in product((0,1),repeat=n)] if all_sets else classes
    for H in sets:
        h=len(H); R=sum(len(L[i]) for i in H)
        base=h*(n-1)-(mu-1)*sum(g[i] for i in H)-F(h,n)*v
        z=R-base
        assert R==h*(n-1)-(mu-1)*sum(g[i] for i in H)-sum(Ax[i] for i in H)
        assert z*z<=F(h*(n-h),n)*K*v
    if all_sets:
        pairs=((set(i for i,b in enumerate(bits) if b==1),set(i for i,b in enumerate(bits) if b==2)) for bits in product(range(3),repeat=n))
    else:pairs=((H,T) for H in classes for T in classes if not H&T)
    checks=0; positive_cross=0
    for H,T in pairs:
        if not H or not T:continue
        rH=sum(len(L[i]) for i in H);rT=sum(len(L[i]) for i in T)
        eH=sum(len(L[i]&H) for i in H)//2;eT=sum(len(L[i]&T) for i in T)//2;eHT=sum(len(L[i]&T) for i in H)
        for a,b in [(1,1),(6,1)]:
            S=a*len(H)-b*len(T);U=a*sum(g[i] for i in H)-b*sum(g[i] for i in T)
            Q=a*a*sum(g[i]-1 for i in H)+b*b*sum(g[i]-1 for i in T)
            Aw=[a*len(ns[i]&H)-b*len(ns[i]&T) for i in range(n)]
            val=S*S+Q-2*a*a*eH-2*b*b*eT+2*a*b*eHT
            assert sum(Aw)==U and sum(x*x for x in Aw)==val
            assert U*U<=n*val<=n*(S*S+Q+2*a*b*min(rH,rT))
            if U*U>n*(S*S+Q):positive_cross+=1
            checks+=1
    return len(sets),checks,positive_cross

def polarity(q):
    pts=[(1,x,y) for x in range(q) for y in range(q)]+[(0,1,x) for x in range(q)]+[(0,0,1)]
    G=nx.Graph();G.add_nodes_from(range(len(pts)))
    for i,j in combinations(range(len(pts)),2):
        x,y=pts[i],pts[j]
        if (x[0]*y[2]+x[2]*y[0]-2*x[1]*y[1])%q==0:G.add_edge(i,j)
    return G

def hist(t):
    n=(t+1)**2; h=7*n//30;K=10*t-16;v=18*h
    assert (t*n)%2==0 and (t+3)*(t-4)<=n-1
    assert 18*K<=F(t*t,2500)
    r=3*h-F(h*v,n)+ceil_sqrt(F(h*(n-h)*K*v,n))
    coarse=h*(3+F(t,50));assert r<=coarse
    S=5*h;U=(5*t+21)*h;Q=(37*t+68)*h
    gap=U*U-n*(S*S+Q+12*coarse)
    assert gap>0
    assert h*(160*t+416)>n*(37*t+104+F(6*t,25))
    tau=t-F(9,23)
    f=tau*tau+(n-2*h)*F(9,23)**2/(t-1)+h*F(78,23)**2/(t+2)
    ideal=tau*tau+n*(F(8,15)*F(9,23)**2/(t-1)+F(7,30)*F(78,23)**2/(t+2))
    assert f<=ideal<n
    assert n-ideal==F(2*(23*t**3+819*t*t-3231*t+1093),2645*(t-1)*(t+2))
    return {'t':t,'order':n,'extreme_count':h,'signed_gap':str(gap),'waterfill_dual_slack':str(n-f)}

if __name__=='__main__':
    count=sets=checks=positive=0
    for G in nx.graph_atlas_g():
        if len(G)<3 or min(dict(G.degree()).values())<2:continue
        if any(len(set(G[i])&set(G[j]))>1 for i,j in combinations(G,2)):continue
        a,b,c=check(G,True);count+=1;sets+=a;checks+=b;positive+=c
    pol=[]
    for q in [3,5,7,11,17]:
        G=polarity(q);a,b,c=check(G);pol.append({'q':q,'n':len(G),'capacity_checks':a,'signed_checks':b,'cross_required':c})
    extra=[]
    for q in [7,11,17]:
        G=nx.disjoint_union(polarity(q),nx.complete_graph(3));a,b,c=check(G);assert c>0;extra.append({'q':q,'n':len(G),'capacity_checks':a,'signed_checks':b,'cross_required':c})
    params=sorted(set(range(450000,450101))|{10**i for i in range(6,13)})
    out={'atlas_graphs':count,'atlas_capacity_checks':sets,'atlas_signed_checks':checks,'atlas_cross_correction_required':positive,'polarity':pol,'cross_term_positive_controls':extra,'histograms_checked':len(params),'examples':[hist(t) for t in [450000,450001,10**6,10**9]],'all_passed':True}
    for t in params:hist(t)
    print(json.dumps(out,indent=2,sort_keys=True))
