#!/usr/bin/env python3
"""Exact audit of the optimized-boundary vacancy obstruction.
No LP solver, floating point, or large graph existence assumptions.
The large-shift checks concern parameter arithmetic and local profiles only.
"""
from itertools import combinations, product
from collections import Counter
import json
import networkx as nx


def family(u):
    t=2*u*(u-1);p=(u-1)**2;b=t-u
    s=t*t-2*u**3+4*u*u-u;K=s-t*t-1+u*b
    return t,p,b,s,K


def Q(t,s,w):
    return t*(t+1)+t*w*w+(2*(s-1)-2*t*t-3*t)*w


def profiles(u,i,fast=True):
    t,p,b,s,K=family(u)
    f=(-p,1-p,0,1)[i];eta=int(i>=2)
    d=b+f-eta;target=K+u*(f-eta)
    # The min and max row weight for n negative-type neighbors are
    # -p*n and d-p*n. This gives an exact interval, not a heuristic.
    if fast:
        lo=max(0,(-target+p-1)//p);hi=min(d,(d-target)//p)
    else:
        lo=0;hi=d
    for n in range(lo,hi+1):
        for n1 in range(n+1):
            l1=target+p*n-n1;l0=d-n-l1
            if l0>=0 and l1>=0:
                yield n-n1,n1,l0,l1


def field_polarity(m):
    q=2**m;poly={1:3,2:7,3:11,4:19}[m]
    def mul(a,b):
        c=0
        while b:
            if b&1:c^=a
            b>>=1;a<<=1
            if a&q:a^=poly
        return c
    pts=[(1,y,z) for y,z in product(range(q),repeat=2)]+[(0,1,z) for z in range(q)]+[(0,0,1)]
    g=nx.empty_graph(len(pts))
    for i,j in combinations(g,2):
        a,b,c=(mul(x,y) for x,y in zip(pts[i],pts[j]))
        if a^b^c==0:g.add_edge(i,j)
    return g


def graph_check(g,cnt):
    if not g:return
    A={v:set(g[v]) for v in g};V=set(g);d={v:len(A[v]) for v in V};q=min(d.values())
    if q<2 or q%2 or max(d.values())>q+1:return
    t=q*q+q+1-len(V)
    if t<0 or any(len(A[x]&A[y])>1 for x,y in combinations(V,2)):return
    L={x:{y for y in V-{x} if not A[x]&A[y]} for x in V}
    C={x for x in V if d[x]==q};O=V-C;s=len(C)-(t+1)*(q-t)
    z={x:len(A[x]&C)-(t+1)*(x in O) for x in V}
    assert min(z.values())>=0
    cnt['genuine_graphs']+=1;cnt['irregular_graphs']+=bool(O)
    for v in V:
        H=A[v]
        if not H<=C:continue
        U=C-H-{v};W=O-{v};m=len(H);I=int(v in C)
        R=sum(z[x] for x in W);ell=len(L[v]&O)
        a=sum(len(A[h]&H) for h in H);eta={y:len(A[y]&H) for y in U}
        assert all(e in (0,1) for e in eta.values())
        K0=t*t+t*(1-I)+1-s
        assert sum(z[h]-t for h in H)==ell-K0
        assert len(U)-sum(eta.values())+m-a==(1+I)*q+s-1-t*(t+1)-(t-I-1)*(1-I)+K0-ell
        cnt['heavy_count_identities']+=2
        for u in range(t+1):
            b=t-u;K=s-t*t-1+u*b;f={y:z[y]-b for y in U}
            for y in U:
                assert len(A[y]&U)==b+f[y]-eta[y]
                value=sum(f[w] for w in A[y]&U)
                expected=K+u*(f[y]-eta[y])+len(L[y]&O)-sum(z[h]-t for h in A[y]&H)-sum(z[x] for x in A[y]&W)
                assert value==expected
                cnt['actual_row_identities']+=1
                cnt['actual_nonzero_row_corrections']+=value!=K+u*(f[y]-eta[y])
            for p in (1,2,3,4,8,16):
                def gap(f,e):return 2*p*(f*f-f*e)-(2*p-1)*f*(f-1)+p*(p-1)*(1-e)
                Hgap=sum(gap(z[h]-t,len(A[h]&H)) for h in H)
                Ugap=sum(gap(f[y],eta[y]) for y in U)
                DeltaW=sum(z[x]*(z[x]-1) for x in W)
                Wdef=sum(z[x]*len(A[x]&U) for x in W)-(t+1)*R
                Delta=DeltaW+sum((z[h]-t)*(z[h]-t-1) for h in H)+sum(f[y]*(f[y]-1) for y in U)
                Tdef=Wdef+sum((z[h]-t)**2-(z[h]-t)*len(A[h]&H) for h in H)+sum(f[y]**2-f[y]*eta[y] for y in U)
                vac=len(U)-sum(eta.values())+m-a
                extra=2*p*Tdef-(2*p-1)*Delta+p*(p-1)*vac
                assert extra==Hgap+Ugap+2*p*Wdef-(2*p-1)*DeltaW
                assert extra>=Hgap+Ugap>=0
                cnt['actual_retained_gap_checks']+=1
                cnt['positive_actual_retained_gap']+=extra>0


def main():
    cnt=Counter();examples=[];dual_rows=[]
    graphs=nx.graph_atlas_g()+[nx.cycle_graph(i) for i in range(3,12) if i!=4]
    for m in (1,2,3,4):
        g=field_polarity(m);graphs.append(g);q=2**m
        for x in g:
            if g.degree(x)==q:graphs.append(g.subgraph(set(g)-{x}).copy())
        if m==1:graphs += [g.subgraph(set(g)-set(xs)).copy() for xs in combinations(g,2)]
    for g in graphs:graph_check(g,cnt)
    for u in range(3,502,2):
        t,p,b,s,K=family(u)
        assert t%2==0 and s%2==1 and 1<=s<=t*t+1
        assert 2*p==t-2*u+2 and Q(t,s,u)==2*p*(t-2*u-p+1)
        assert K==u*u-u-1==b-p==p+u-2
        assert s-1-t-t*b==u-1 and t-2-(u-1+2*p)==u-3
        assert (t-2)*(u-1)<2*u*(u-1)**2<(t-2)*u
        if u>=5:
            assert (u-1)*(u-3)>u-1
            assert (p-2)*(p-3)+2*(u-2)*(p+1)>0
        cnt['family_parameter_checks']+=1
        ws=range(1,t+1) if u<=51 else sorted({1,2,u-2,u-1,u,u+1,u+2,t//2,t//2+1,t})
        for w in ws:
            two=2*Q(t,s,w)-(t-2*w)*(t-2*w+2)
            assert two==2*(w-u)*((t-2)*w-2*u*(u-1)**2)>=0
            assert Q(t,s,w)>=0
            for P in (1,2,max(1,t//2-w),max(1,t//2-w+1),t+1):
                assert (t-2*w)*(t-2*w+2)-4*P*(t-2*w-P+1)==4*(P-t//2+w)*(P-t//2+w-1)>=0
                assert Q(t,s,w)>=2*P*(t-2*w-P+1)
                cnt['old_test_checks']+=1
        # Enumerate ALL integer local profiles using exact interval bounds.
        # Large u replay is quadratic in u overall, not a dense graph test.
        for i in range(4):
            pr=list(profiles(u,i))
            assert pr
            if u<=21:assert pr==list(profiles(u,i,False));cnt['brute_profile_crosschecks']+=1
            for n0,n1,l0,l1 in pr:
                n=n0+n1
                if i<2:
                    e=i;assert p*(u-n)==(u-1)*e+n0+l0>=0
                    assert n<=u
                    if n==u:assert e==n0==l0==0;cnt['exceptional_profiles']+=1
                    else:assert l0>=p-2*u+2;cnt['normal_vacancy_profiles']+=1
                if i==2:
                    assert p*n==p+u-1-n0-l0 and n<=1
                    cnt['V0_profiles']+=1
                cnt['local_profiles']+=1
                if u==3:
                    # Dual for exact 4-type reciprocity constraints.
                    col=[int(i<2),int(i>=2),int(i in (1,3))]+[( (n0,n1,l0,l1)[k] if i==j else -(n0,n1,l0,l1)[j] if i==k else 0) for j,k in combinations(range(4),2)]
                    dual=(33,99,-123,-93,20,123,69,-24,-6)
                    dot=sum(x*y for x,y in zip(col,dual));assert dot>=0
                    dual_rows.append([i,n0,n1,l0,l1,dot])
                # Genuine star realizing the labelled local row (not a global
                # shifted-order witness), for a small representative range.
                if u<=11:
                    star=nx.star_graph(n0+n1+l0+l1);labels=[0]*n0+[1]*n1+[2]*l0+[3]*l1
                    assert nx.is_tree(star)
                    assert sum((-p,1-p,0,1)[labels[x-1]] for x in star[0])==K+u*((-p,1-p,0,1)[i]-int(i>=2))
                    cnt['labelled_star_controls']+=1
        if u in (3,5,7,9,11,21,101,501):examples.append(dict(u=u,t=t,s=s,p=p,margin=(u-1)*(u-4)))
    # The target leading count vector is (2,10,10,0,...,0) for u=3.
    assert sum(x*y for x,y in zip((33,99,-123,-93,20,123,69,-24,-6),(2,10,10,0,0,0,0,0,0)))==-174
    assert len(dual_rows)==12
    # Finite reciprocity budget: check all bounded nonnegative small counts.
    for u in (5,7,9,11):
        L=(u-1)*(u-3)
        for A,B,q,E in product(range(12),repeat=4):
            if 2*q<=A+B+E and u*A<=(u-1)*B+E and L*B<=(u-1)*q+E:
                assert (L-u+1)*q<=(L+1)*E
                cnt['finite_budget_checks']+=1
    assert cnt['genuine_graphs']==57 and cnt['positive_actual_retained_gap']>0
    print(json.dumps({'all_passed':True,'counts':dict(sorted(cnt.items())),'examples':examples,'u3_dual_rows':dual_rows,'u3_dual_target':-174},indent=2,sort_keys=True))

if __name__=='__main__':main()
