#!/usr/bin/env python3
"""Exact replay of defect recycling, including genuine graph controls."""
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


def split(q,t,s,u,I):
    b=t-u;N=q*q+q+1-t;c=(t+1)*(q-t)+s
    S=(q+t+1)*c-(t+1)*N
    F=c*(c-1)-(2*t+1)*S-t*(t+1)*(N-c)-t*(N-2*c)
    H0=q-t*(1-I);m=q+1-I;K0=t*t+t*(1-I)+1-s
    return F+2*t*I*H0-H0*H0+(2*u-1)*(S-H0)+b*(b+1)*(c-I)-u*(u-1)*m+2*u*K0


def bound(t,s,u):
    M=t+s+4*s*(t+1)
    C=t+(t*t+1-s)+t*M+1
    B=2*C+2*s+2
    X=12*B*B
    E0=X*(M*M+t*t+1-s+M+1)+M*comb(X,2)
    bounds=[2*(E0-coefficients(t,s,u,I)[-1]+X*(M+1))-split(0,t,s,u,I) for I in (0,1)]
    q=max(100*(t+1)**5,12,6*(t+1+M)+3,1+max(bounds))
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
        OO=[(x,y) for x,y in combinations(W,2) if y in L[x]]
        for x,y in OO:
            assert len(A[x]&JJ)+len(A[y]&JJ)<=m
            cnt['internal_O_leave_checks']+=1
        eO=sum(len(L[x]&O) for x in O)//2
        internal_ok=all(3*(len(A[x]&E)+len(A[y]&E))>=2*q for x,y in OO)
        if internal_ok:
            assert eO<=len(T)*(M+1)+ell
            cnt['internal_concentration_controls']+=1
            cnt['positive_internal_concentration_controls']+=bool(OO)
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
            deltaH=sum((z[h]-t)*(z[h]-t-1) for h in H)
            deltaU=sum((z[y]-b)*(z[y]-b-1) for y in U)
            deltaW=sum(z[x]*(z[x]-1) for x in W)
            delta=deltaH+deltaU+deltaW
            assert 2*D>=deltaU
            assert 2*(CH-(t-I)*(ell-K0))>=deltaH
            assert CO-(t+1)*R>=deltaW
            assert delta>=0
            assert 2*eO+delta+2*u*(R+ell)==split(q,t,s,u,I)==Q*q+split(0,t,s,u,I)
            assert 2*exact+delta<=2*(L_UO-R-ell)
            final=(2*t-2*(1+I)*u-Q)*q+2*u*R+(4*u-2*I-4)*ell+2*u*(m-a)
            assert final<=2*(L_UO-R-ell-C0+eO-ell)-split(0,t,s,u,I)
            cnt['positive_delta_controls']+=delta>0
            cnt['exact_recycled_ledgers']+=1
            cnt['exact_ledgers']+=1
            cnt['positive_square_defects']+=D>0


def generic_fan_pair_check(g,cnt):
    V=set(g); A={v:set(g[v]) for v in V}; d={v:len(A[v]) for v in V}
    if any(len(A[x]&A[y])>1 for x,y in combinations(V,2)):return
    L={v:{w for w in V-{v} if not(A[v]&A[w])} for v in V}
    for h in V:
        for k in sorted({d[x] for x in V if d[x]%2 and L[x]=={h}}):
            J={x for x in V if d[x]==k and L[x]=={h}}
            assert J<=A[h]
            B=set().union(*(A[x]-{h} for x in J))
            for x,y in combinations(V-{h},2):
                if d[x]==d[y]==k and y in L[x]:
                    assert len(A[x]&J)+len(A[y]&J)<=1
                    assert not (x in B and y in B)
                    cnt['generic_positive_fan_pair_checks']+=1
                    cnt['generic_one_endpoint_in_block']+=bool({x,y}&B)


def main():
    cnt=Counter(); examples=[]
    graphs=nx.graph_atlas_g()+[nx.cycle_graph(i) for i in range(3,12) if i!=4]
    for m in (1,2,3,4):
        g=field_polarity(m);graphs.append(g)
        q=2**m; absolute=[x for x in g if g.degree(x)==q]
        for x in absolute:graphs.append(g.subgraph(set(g)-{x}).copy())
        if m==1:graphs += [g.subgraph(set(g)-set(xs)).copy() for xs in combinations(g,2)]
    for g in graphs:check(g,cnt)
    control=nx.from_sparse6_bytes(b':U__@_bbC`CaD`EdFG_BgHIeFIaCJeKaLM_HMbGNcLOfKPQdMN`QRS')
    for g in nx.graph_atlas_g()+[control]:generic_fan_pair_check(g,cnt)
    assert cnt['generic_positive_fan_pair_checks']>0
    assert cnt['heavy_C'] and cnt['heavy_O'] and cnt['positive_R'] and cnt['positive_ell']
    for f in range(-500,501):
        for eta in (0,1):
            assert 2*(f*f-f*eta)>=f*(f-1)>=0
            cnt['integer_defect_checks']+=1
    for t in range(2,82,2):
        prev=[];new=[]
        for s in range(1,t*t+2,2):
            def Q(u):return coefficients(t,s,u,0)[4]
            oldgap=max(t-2*u-Q(u) for u in range(1,t+1))
            u=max(range(2,t+1),key=lambda u:2*(t-2*u)-Q(u))
            newgap=2*(t-2*u)-Q(u)
            if oldgap>0:prev.append(s)
            if newgap>0:
                new.append(s);M,C,B,X,E0,q=bound(t,s,u)
                assert q%2==0 and q>=100*(t+1)**5 and q>=6*(t+1+M)+3
                for I in (0,1):
                    K,K0,U0,A0,Qv,C0=coefficients(t,s,u,I)
                    assert split(q,t,s,u,I)==Qv*q+split(0,t,s,u,I)
                    assert (2*t-2*(1+I)*u-Qv)*q>2*(E0-C0+X*(M+1))-split(0,t,s,u,I)
                    assert 4*u-2*I-4>=0
                    cnt['finite_certificates']+=1
                cnt['extra_over_all_positive_fan_tests']+=oldgap<=0
        if t in (2,4,8,16,36,64,80):examples.append(dict(t=t,old_max=max(prev,default=None),new_max=max(new,default=None)))
    sq=[]
    for r in range(8,2001,4):
        t=r*r;u=r;b=t-r;s0=t+t*b+b//2+1
        for j in range(r//4,r//2-1):
            s=s0+2*j
            assert s%2==1 and s<=t*t+1
            assert coefficients(t,s,u,1)[4]==4*r*j<2*(t-2*r)
            assert 4*j-r+2>=0
            for w in (1,r-1,r,r+1,t):
                assert coefficients(t,s,w,0)[4]-t+2*w==t*(w-r)**2+(4*j-r+2)*w>=0
                cnt['square_polynomial_checks']+=1
            cnt['square_extra_checks']+=1
        if r in (8,12,20,100,2000):sq.append(dict(r=r,t=t,boundary_s=s0,old_last=s0+2*(r//4-1),new_last=s0+2*(r//2-2),additional=r//4-1))
    print(json.dumps(dict(counts=dict(cnt),examples=examples,square_examples=sq),sort_keys=True,indent=2))

if __name__=='__main__':main()
