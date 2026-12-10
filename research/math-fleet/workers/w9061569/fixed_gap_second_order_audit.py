"""Exact fixed-gap family arithmetic and signed weighted path controls."""
import json
import networkx as nx
from itertools import combinations
from random import Random

rng=Random(55202)
counts=dict(parameters=0,gap=0,defect=0,diagonal=0,lower=0,comparison=0,
            graphs=0,irregular=0,signed_paths=0,negative_terms=0,tight=0)
examples=[]
for d in list(range(1,101))+[200,500,1000,10000]:
    h=d+1; M=2*d+1; U=100*h**4
    for u0 in (U,U+1,U+100,U*U):
        u=u0+int(d%2==0 and u0%2==0)
        r=u*u-2*u+d; t=2*r+2*u; b=2*r+u
        F=-(d-1)*(u-1); K=r-(d-1)*u+2*d-1
        s=1+t+t*b+F
        assert s%2==1 and 1<=s<=t*t+1
        assert t-2>(d+1)*(u-1) and u>d*d
        assert r*(2*u+r-1)>2*d*d
        assert r*r+(2*u-9)*r+2*u+2>=2*u
        assert K==s-t*t-1+u*b
        Q=lambda w:t*(t+1)+t*w*w+(2*(s-1)-2*t*t-3*t)*w
        assert Q(u)==2*r*(r+1)+2*d*d
        assert (b-u+1)*F+Q(u)-t*K+u*(t-2)==2*r+F
        assert (2*M+d)*u+M*M<r
        v0=(d+1)*(u-1)+M*d*d
        l0=2*M*v0; A=2*M*d*d; l1=2*d*u+2*d+2*M*M*d*d
        assert u-1+l0+A+l1<r+u-d
        assert u<=r and u*u<=2*r and d**3+5*d*d+d<=r
        assert d*d+5*d+6<u
        counts['parameters']+=1
        for j in (-u,-100,-2,-1,0,1,2,100,u):
            w=u+j; g=2*Q(w)-(t-2*w)*(t-2*w+2)
            assert g==4*d*d+2*(t-2)*j*(j+1)-4*(d+1)*(u-1)*j
            assert g>=4*d*d and (g==4*d*d)==(j==0)
            counts['gap']+=1
        for k in (range(-d,d+1) if d<=100 else (-d,-d+1,0,d-1,d)):
            lower=K*(r+2*u+k)-u*(r+k)+r*r-k*k
            upper=(r+k+1)*(2*r+F+d*d)+2*d*d
            delta=lower-upper
            expanded=r*(u-d*d+d-k-2)-d*d*k-3*d*d+d*k-2*d*u*u+5*d*u-d-k*k-k*u+2*u*u-3*u+1
            assert delta==expanded and delta>=r*(u-d*d-5*d-6)>0
            counts['comparison']+=1
            for n in (u,u+1,u+d):
                diag=n*n+r+u+k-n
                assert diag>=u*u+r+k
                counts['diagonal']+=1
                value=K*(r+u+k)+u*(K+u*(-r+k)-(r+u+k-n))
                for extra in (0,1,r):
                    S=value+(r-k)*(diag+extra)
                    assert S>=lower>upper
                    counts['lower']+=1
        if d in (2,3,10,100) and u0==U:
            examples.append(dict(d=d,u=u,t=t,s=s,gap=2*d*d,comparison_min=min(
                K*(r+2*u+k)-u*(r+k)+r*r-k*k-((r+k+1)*(2*r+F+d*d)+2*d*d)
                for k in range(-d,d+1))))
for x in range(-10000,10001):
    assert 2*max(-x,0)<=x*(x-1)
    assert max(x,0)**2<=max(x,0)+x*(x-1)
    counts['defect']+=2

# Genuine graph controls for the signed upper bound; P is the exact adjacency square.
for G in nx.graph_atlas_g():
    if len(G)<2 or any(len(set(G[a])&set(G[b]))>1 for a,b in combinations(G,2)):
        continue
    counts['graphs']+=1
    counts['irregular']+=len({d for _,d in G.degree()})>1
    for y in G:
        p={v:len(set(G[y])&set(G[v])) for v in G}
        for _ in range(6):
            f={v:rng.randrange(-3,4) for v in G}
            a=max(p[v]-f[v] for v in G)
            actual=sum(f[v]*p[v] for v in G)
            upper=a*sum(max(f[v],0) for v in G)+sum(max(f[v],0)**2 for v in G)
            assert actual<=upper
            counts['signed_paths']+=1
            counts['negative_terms']+=sum(f[v]<0 and p[v]>0 for v in G)
            counts['tight']+=actual==upper
print(json.dumps(dict(all_passed=True,counts=counts,examples=examples),indent=2,sort_keys=True))
