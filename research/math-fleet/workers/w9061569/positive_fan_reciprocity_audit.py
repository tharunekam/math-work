#!/usr/bin/env python3
"""Integer replay of weighted fan reciprocity; no large-graph existence claim."""
from itertools import combinations, product
from collections import Counter
from math import comb
import json
import networkx as nx


def coefficients(t,s,u,I):
    b=t-u
    K=s-t*t-1+u*b
    K0=t*t+t*(1-I)+1-s
    U0=s-1-t*(t+1)
    A0=(t+1)*(s-t*t-1)+K0-b*U0
    Q=t*(t+1)+t*u*u+(2*(s-1)-2*t*t-3*t)*u
    C0=(b-u)*A0-K*U0+u*(t-I-1)*(1-I)-(u+t-I)*K0
    return K,K0,U0,A0,Q,C0


def bound(t,s,u):
    M=t+s+4*s*(t+1)
    C=t+(t*t+1-s)+t*M+1
    B=2*C+2*s+2
    X=12*B*B
    E0=X*(M*M+t*t+1-s+M+1)+M*comb(X,2)
    constants=[coefficients(t,s,u,I)[-1] for I in (0,1)]
    q=max(100*(t+1)**5,12,6*(t+1+M)+3,E0+max(0,*(-a for a in constants))+1)
    return M,C,B,X,E0,q+(q%2)


def field_polarity(m):
    q=2**m; poly={1:3,2:7,3:11,4:19}[m]
    def mul(a,b):
        c=0
        while b:
            if b&1:c^=a
            b>>=1;a<<=1
            if a&q:a^=poly
        return c
    pts=[(1,y,z) for y,z in product(range(q),repeat=2)]+[(0,1,z) for z in range(q)]+[(0,0,1)]
    g=nx.Graph();g.add_nodes_from(range(len(pts)))
    for i,j in combinations(range(len(pts)),2):
        a,b,c=(mul(x,y) for x,y in zip(pts[i],pts[j]))
        if a^b^c==0:g.add_edge(i,j)
    return g


def check(g,cnt):
    if not g:return
    V=set(g); N=len(V); A={v:set(g[v]) for v in V}; d={v:len(A[v]) for v in V}
    q=min(d.values())
    if q<2 or q%2 or max(d.values())>q+1:return
    t=q*q+q+1-N
    if t<0:return
    L={v:set() for v in V}
    for x,y in combinations(V,2):
        h=len(A[x]&A[y])
        if h>1:return
        if h==0:L[x].add(y);L[y].add(x)
    C={v for v in V if d[v]==q}; O=V-C
    s=len(C)-(t+1)*(q-t)
    z={v:len(A[v]&C)-(t+1)*(v in O) for v in V}
    assert min(z.values())>=0
    cnt['graphs']+=1;cnt['irregular']+=bool(O)
    for v in V:
        H=A[v]
        if not H<=C:continue
        I=int(v in C);m=len(H);a=sum(len(A[h]&H) for h in H)
        U=C-H-{v}; W=O-{v};ell=len(L[v]&O);R=sum(z[x] for x in W)
        cnt['heavy_C' if I else 'heavy_O']+=1
        cnt['positive_R']+=R>0;cnt['positive_ell']+=ell>0
        assert all(len(A[y]&H)<=1 for y in U|W)
        J={h:{x for x in W if z[x]==0 and L[x]=={h}} for h in H}
        assert sum(map(len,J.values()))==len(set().union(*J.values()))
        JJ=set().union(*J.values());E=O-JJ
        for h,fan in J.items():
            assert all(x in A[h] for x in fan)
            BB=set().union(*(A[x]-{h} for x in fan)) if fan else set()
            for y in BB:
                if y in O: assert not L[y]&BB
        L_UO=sum(len(L[y]&O) for y in U)
        for y in U:
            for x in L[y]&W:
                assert len(A[x]&JJ)+len(A[y]&JJ)<=m
                assert len(A[x]&E)+len(A[y]&E)>=len(A[x]&O)+len(A[y]&O)-m
                cnt['leave_endpoint_checks']+=1
                cnt['positive_endpoint_checks']+=z[x]>0
        # Exact finite concentration with the observed exceptional set.
        T={w for w in V if 3*len(A[w]&E)>=q}
        # No threshold is assumed for these small controls: verify the weighted
        # overlap upper bound independently for arbitrary observed T cap U.
        X=U&T; M=max([0]+[z[x] for x in V-{v}]);
        rep=sum(z[x]*len(A[x]&X) for x in W)
        assert rep<=R+M*comb(len(X),2)
        cnt['weighted_overlap_checks']+=1
        assert sum(len(L[y]&O) for y in X)<=len(X)*(M*M+max(0,t*t+1-s))+R+M*comb(len(X),2)
        if all(3*(len(A[x]&E)+len(A[y]&E))>=2*q for y in U for x in L[y]&W):
            assert L_UO<=ell+R+len(T)*(M*M+max(0,t*t+1-s)+M+1)+M*comb(len(T),2)
            cnt['observed_concentration_checks']+=1
        for u in range(t+1):
            b=t-u;K,K0,U0,A0,Q,C0=coefficients(t,s,u,I)
            assert len(U)==t*q+U0
            assert sum(z[h] for h in H)==t*m-K0+ell
            AA=sum(z[y]-b for y in U)
            assert AA==(s-1-t-t*b)*q+A0-R-ell
            eta={y:len(A[y]&H) for y in U};Htot=sum(eta.values())
            assert Htot==(t-I-1)*m-K0+ell+(m-a)
            D=sum((z[y]-b)**2-(z[y]-b)*eta[y] for y in U)
            CH=sum((z[h]-t)*len(A[h]&U) for h in H)
            CO=sum(z[x]*len(A[x]&U) for x in W)
            assert D>=0 and CH>=(t-I)*(ell-K0) and CO>=(t+1)*R
            assert (b-u)*AA-K*len(U)+u*Htot-L_UO+CH+CO+D==0
            exact=(t-(1+I)*u-Q)*q+2*u*R+(3*u-I-1)*ell+u*(m-a)+C0
            assert exact<=L_UO-R-ell
            cnt['exact_ledgers']+=1
            cnt['positive_square_defects']+=D>0


def main():
    cnt=Counter(); examples=[]
    graphs=nx.graph_atlas_g()+[nx.cycle_graph(i) for i in range(3,12) if i!=4]
    for m in (1,2,3,4):
        g=field_polarity(m);graphs.append(g)
        q=2**m; absolute=[x for x in g if g.degree(x)==q]
        for x in absolute:graphs.append(g.subgraph(set(g)-{x}).copy())
        if m==1:graphs += [g.subgraph(set(g)-set(xs)).copy() for xs in combinations(g,2)]
    for g in graphs:check(g,cnt)
    assert cnt['heavy_C'] and cnt['heavy_O'] and cnt['positive_R'] and cnt['positive_ell']
    for t in range(2,82,2):
        prev=[];new=[]
        for s in range(1,t*t+2,2):
            # Old optimum is near (2t^2+3t-2(s-1))/(2t); the
            # improved coefficient replaces the linear term by +2u.
            def Q(u):return coefficients(t,s,u,0)[4]
            us=range(0,t+1)
            old=min(Q(u) for u in us)
            u=min(range(1,t+1),key=lambda u:Q(u)-t+2*u)
            newgap=t-2*u-Q(u)
            for I in (0,1):
                K,K0,U0,A0,Qv,C0=coefficients(t,s,u,I);b=t-u
                for q in (0,2):
                    expr=(b-u)*((s-1-t-t*b)*q+A0)-K*(t*q+U0)+u*((t-I-1)*(q+1-I)-K0)-(t-I)*K0
                    assert expr==(t-(1+I)*u-Qv)*q+C0
                    cnt['coefficient_checks']+=1
            if old<0:prev.append(s)
            if newgap>0:
                new.append(s);M,C,B,X,E0,q=bound(t,s,u)
                assert q%2==0 and q>=100*(t+1)**5 and q>=6*(t+1+M)+3
                for I in (0,1):
                    assert (t-(1+I)*u-Q(u))*q+coefficients(t,s,u,I)[-1]>E0
                cnt['finite_certificates']+=1
                cnt['extra_over_negative_Q']+=old>=0
        if t in (2,4,8,16,36,64,80):examples.append(dict(t=t,old_max=max(prev,default=None),new_max=max(new,default=None)))
    sq=[]
    for r in range(4,2001,4):
        t=r*r;u=r;b=t-r;s0=t+t*b+b//2+1
        assert coefficients(t,s0,u,0)[4]==0
        for j in range(1,r//4):
            s=s0+2*j
            assert s%2==1 and s<=t*t+1
            assert coefficients(t,s,u,1)[4]==4*r*j<t-2*r
            assert t*(t+1)+t*u*u+(2*(s-1)-2*t*t-3*t)*u>=0
            cnt['square_extra_checks']+=1
        if r in (4,8,12,20,100,2000):sq.append(dict(r=r,t=t,boundary_s=s0,last_s=s0+2*(r//4-1),new_after_boundary=r//4-1))
    print(json.dumps(dict(counts=dict(cnt),examples=examples,square_examples=sq),sort_keys=True,indent=2))

if __name__=='__main__':main()
