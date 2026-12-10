#!/usr/bin/env python3
"""Exact integer audit for optimized defect recycling; no large graph existence claims."""
from itertools import combinations
from collections import Counter
from math import comb
import json
import networkx as nx
try:
    from defect_recycling_audit import coefficients, split, field_polarity
except ModuleNotFoundError:
    from erdos552_defect_recycling_audit import coefficients, split, field_polarity


def params(t,s,u,I):
    K,K0,U0,A0,Q,C0=coefficients(t,s,u,I)
    V0=U0-(t-I-1)*(1-I)+K0
    return Q,C0,V0


def ellcoef(u,p,I):
    return 2*u*(p+1)+p*(p-1)-2*p*(I+3)+2


def leading(t,u,p,I,Q):
    return 2*p*(t-(1+I)*u)-Q-p*(p-1)*(1+I)


def rhs(t,s,u,p,I):
    M=t+s+4*s*(t+1); B=2*(t+t*t+1-s+t*M+1)+2*s+2; D=12*B*B
    E0=D*(M*M+t*t+1-s+M+1)+M*comb(D,2)
    Q,C0,V0=params(t,s,u,I)
    return 2*p*(E0-C0)+2*(2*p-1)*D*(M+1)-(2*p-1)*split(0,t,s,u,I)+p*(p-1)*V0


def opt_p(t,u):
    return max(1,(t-2*u)//2+1)


def opt_bound(t,u):
    p=opt_p(t,u)
    return 2*p*(t-2*u-p+1)


def graph_check(g,cnt):
    if not g:return
    V=set(g); A={v:set(g[v]) for v in V}; d={v:len(A[v]) for v in V}; q=min(d.values())
    if q<2 or q%2 or max(d.values())>q+1:return
    t=q*q+q+1-len(V)
    if t<0:return
    if any(len(A[x]&A[y])>1 for x,y in combinations(V,2)):return
    L={x:{y for y in V-{x} if not A[x]&A[y]} for x in V}
    C={x for x in V if d[x]==q}; O=V-C;s=len(C)-(t+1)*(q-t)
    z={x:len(A[x]&C)-(t+1)*(x in O) for x in V}
    cnt['graphs']+=1;cnt['irregular']+=bool(O)
    for v in V:
        H=A[v]
        if not H<=C:continue
        I=int(v in C);m=len(H);a=sum(len(A[h]&H) for h in H)
        U=C-H-{v};W=O-{v};ell=len(L[v]&O);R=sum(z[x] for x in W)
        LUO=sum(len(L[y]&O) for y in U);eO=sum(len(L[x]&O) for x in O)//2
        eta={y:len(A[y]&H) for y in U};Htot=sum(eta.values())
        Vvac=len(U)-Htot+m-a
        for u in range(t+1):
            b=t-u;K,K0,U0,A0,Q,C0=coefficients(t,s,u,I);_,_,V0=params(t,s,u,I)
            assert Vvac==(1+I)*q+V0-ell>=0
            Delta=sum((z[h]-t)*(z[h]-t-1) for h in H)+sum((z[y]-b)*(z[y]-b-1) for y in U)+sum(z[x]*(z[x]-1) for x in W)
            Tdef=sum((z[y]-b)**2-(z[y]-b)*eta[y] for y in U)+sum((z[h]-t)**2-(z[h]-t)*len(A[h]&H) for h in H)+sum(z[x]*len(A[x]&U) for x in W)-(t+1)*R
            base=(t-(1+I)*u-Q)*q+2*u*R+(3*u-I-1)*ell+u*(m-a)
            assert base+Tdef==LUO-R-ell-C0
            w=split(0,t,s,u,I)
            assert 2*eO+Delta+2*u*(R+ell)==Q*q+w
            for p in (1,2,3,4,5,8,16,32):
                assert 2*p*Tdef>=(2*p-1)*Delta-p*(p-1)*Vvac
                new=leading(t,u,p,I,Q)*q+2*u*R+ellcoef(u,p,I)*ell+2*p*u*(m-a)
                target=2*p*(LUO-R-ell-C0)+2*(2*p-1)*(eO-ell)-(2*p-1)*w+p*(p-1)*V0
                assert new<=target
                cnt['generalized_actual_ledgers']+=1
                cnt['strict_defect_controls']+=2*p*Tdef>(2*p-1)*Delta-p*(p-1)*Vvac
            cnt['base_ledgers']+=1


def main():
    cnt=Counter();examples=[];square=[]
    graphs=nx.graph_atlas_g()+[nx.cycle_graph(i) for i in range(3,12) if i!=4]
    for m in (1,2,3,4):
        g=field_polarity(m);graphs.append(g);q=2**m
        for x in [x for x in g if g.degree(x)==q]:graphs.append(g.subgraph(set(g)-{x}).copy())
        if m==1:graphs += [g.subgraph(set(g)-set(xs)).copy() for xs in combinations(g,2)]
    for g in graphs:graph_check(g,cnt)
    assert cnt['graphs']==57 and cnt['base_ledgers']==236
    for p in range(1,101):
        for f in range(-500,501):
            for eta in (0,1):
                diff=2*p*(f*f-f*eta)-(2*p-1)*f*(f-1)+p*(p-1)*(1-eta)
                assert diff==((f+p-1)*(f+p) if eta==0 else f*(f-1))>=0
                cnt['supporting_line_checks']+=1
                cnt['supporting_line_equalities']+=diff==0
        for u in (2,3,4,8,100):
            for I in (0,1):
                assert ellcoef(u,p,I)>=(p-2)*(p-3)>=0
                cnt['coefficient_nonnegativity_checks']+=1
    for t in range(2,82,2):
        us=range(2,t+1)
        for u in us:
            p=opt_p(t,u)
            assert opt_bound(t,u)==max(2*P*(t-2*u-P+1) for P in range(1,t+2))
            if t>=2*u:assert 2*opt_bound(t,u)==(t-2*u)*(t-2*u+2)
            cnt['optimizer_checks']+=1
        prev=[];new=[]
        for s in range(1,t*t+2,2):
            def Q(u):return coefficients(t,s,u,0)[4]
            oldgap=max(2*(t-2*u)-Q(u) for u in us)
            # Include all previous positive-fan choices, including u=1.
            older_gap=max(t-2*u-Q(u) for u in range(1,t+1))
            u=max(us,key=lambda u:opt_bound(t,u)-Q(u));p=opt_p(t,u)
            gap=opt_bound(t,u)-Q(u)
            if max(oldgap,older_gap)>0:prev.append(s)
            if gap>0:
                new.append(s)
                M=t+s+4*s*(t+1)
                q=max(100*(t+1)**5,12,6*(t+1+M)+3,1+max(rhs(t,s,u,p,I) for I in (0,1)))
                q+=q%2
                for I in (0,1):
                    Qv,C0,V0=params(t,s,u,I)
                    assert leading(t,u,p,I,Qv)*q>rhs(t,s,u,p,I)
                    assert ellcoef(u,p,I)>=0
                    assert split(q,t,s,u,I)==Qv*q+split(0,t,s,u,I)
                    cnt['finite_certificates']+=1
                cnt['extra_over_previous_tests']+=max(oldgap,older_gap)<=0
            if t>=2*u:
                assert 2*(Q(u)-opt_bound(t,u))==t*t+2*(t-2)*u*u+2*(2*s-2*t*t-t)*u
                cnt['optimized_polynomial_checks']+=1
        if t in (2,4,8,16,36,64,80):examples.append(dict(t=t,old_max=max(prev,default=None),new_max=max(new,default=None)))
    for r in range(8,2001,4):
        t=r*r;u=r;p=opt_p(t,u);b=t-r;s0=t+t*b+b//2+1
        J=r**3//8-r*r//2+3*r//4-1
        assert 2*opt_bound(t,u)==(t-2*r)*(t-2*r+2)
        assert opt_bound(t,u)==4*r*J+2*r
        assert J-r//2+2==r**3//8-r*r//2+r//4+1>0
        assert s0+2*J==t*t-3*r**3//4+r*r//2+r-1<=t*t+1
        for j in {r//2-1,(r//2-1+J)//2,J}:
            s=s0+2*j
            assert coefficients(t,s,r,0)[4]==4*r*j<opt_bound(t,r)
            assert 4*j-r+4>=r
            for w in (2,r-1,r,r+1,t):
                assert coefficients(t,s,w,0)[4]-2*(t-2*w)==t*(w-r)**2-t+(4*j-r+4)*w>=0
                cnt['square_separation_checks']+=1
            assert coefficients(t,s,1,0)[4]-t+2==t*(1-r)**2+4*j-r+2>=0
        cnt['square_parameter_certificates']+=1
        if r in (8,12,20,100,2000):square.append(dict(r=r,t=t,s0=s0,new_last=s0+2*J,previous_r_last=s0+2*(r//2-2),additional=J-r//2+2))
    print(json.dumps(dict(counts=dict(cnt),examples=examples,square_examples=square),sort_keys=True,indent=2))

if __name__=='__main__':main()
