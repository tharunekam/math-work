"""Exact controls for the near-bipartite leave obstruction (not a Ramsey proof)."""
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
import json
import networkx as nx


def ceil_sqrt(x):
    x=F(x); k=isqrt(x.numerator//x.denominator)
    return k if k*k==x else k+1


def nearest_parity(x, d):
    k=(x-d)//2
    a,b=d+2*k,d+2*(k+1)
    return min((a,b),key=lambda z:(abs(x-z),z))


def square_dist(x):
    q=isqrt(x)
    return min(x-q*q,(q+1)**2-x)


def projective_incidence(p):
    pts=[(1,a,b) for a,b in product(range(p),repeat=2)]
    pts += [(0,1,a) for a in range(p)]+[(0,0,1)]
    n=len(pts); G=nx.Graph(); G.add_nodes_from(range(2*n))
    for i,u in enumerate(pts):
        for j,v in enumerate(pts):
            if sum(a*b for a,b in zip(u,v))%p==0:
                G.add_edge(i,n+j)
    return G


def data(G):
    n=len(G); A=[set(G.neighbors(i)) for i in range(n)]
    d=len(A[0]); assert all(len(a)==d for a in A)
    L=[set(range(n))-{i} for i in range(n)]
    seen=set()
    for a in A:
        for i,j in combinations(sorted(a),2):
            assert (i,j) not in seen
            seen.add((i,j)); L[i].remove(j); L[j].remove(i)
    r=n-1-d*(d-1); assert all(len(a)==r for a in L)
    return n,d,r,A,L


def cut(D,T,stats):
    n,d,r,A,L=D
    if not T or len(T)==n: return
    s=[1 if i in T else -1 for i in range(n)]
    m=F(sum(s),n); M=d-1+r
    v=[sum(s[j] for j in A[i]) for i in range(n)]
    assert all((x-d)%2==0 for x in v)
    hrow=[sum(s[j]==s[i] for j in L[i]) for i in range(n)]
    h=max(hrow); eps=F(sum(hrow),n); E=sum(hrow)//2
    assert 2*E==sum(hrow); assert r*abs(m)<=eps
    c=[sum(v[i] for i in range(n) if s[i]==sgn)*F(1,sum(x==sgn for x in s)) for sgn in (1,-1)]
    a=(c[0]-c[1])/2; offset=(d-a)*m
    assert c==[offset+a,offset-a]
    y=[v[i]-a*s[i]-offset for i in range(n)]
    assert sum(y)==sum(z*t for z,t in zip(y,s))==0
    V=sum(z*z for z in y)/n; W=F(sum(x*x for x in hrow),n)
    assert W<=h*eps
    assert a*a<=M
    assert (1-m*m)*(M-a*a)==2*eps+V-2*r*m*m
    assert 0<=(1-m*m)*(M-a*a)<=2*eps+V
    w=[x*t for x,t in zip(hrow,s)]
    mw=F(sum(w),n)
    rhs=[2*(sum(w[j]-mw for j in A[i])-a*(w[i]-mw)) for i in range(n)]
    lhs=[sum(y[j] for j in L[i])+r*y[i] for i in range(n)]
    assert lhs==rhs
    q1,q2=(nearest_parity(x,d) for x in c)
    q=(q1-q2)//2; assert (q1-q2)%2==0
    vp=sum(y[i]*y[i] for i in range(n) if s[i]==1)/len(T)
    vm=sum(y[i]*y[i] for i in range(n) if s[i]==-1)/(n-len(T))
    assert abs(c[0]-q1)<=vp and abs(c[1]-q2)<=vm
    assert abs(a-q)<=min(1,V/(1-abs(m)))
    stats['cuts']+=1
    if m: stats['unbalanced_cuts']+=1
    if E: stats['positive_defect_cuts']+=1
    if not E:
        assert m==0 and V==0 if r>0 else True
    if r>0 and not E and r>d-1:
        assert M==q*q and (q-d)%2==0
        stats['exact_bipartite_controls']+=1
    g=r-d+1-2*min(h,ceil_sqrt(2*E))
    if g<=0: return
    stats['positive_gap_cuts']+=1
    if E: stats['positive_defect_gap_cuts']+=1
    if m: stats['unbalanced_gap_cuts']+=1
    if E and ceil_sqrt(2*E)<h: stats['frobenius_improvements']+=1
    assert g*V<=sum(x*z for x,z in zip(y,lhs))/n
    assert g*g*V<=16*M*W
    bound=(2*eps+V)/(1-m*m)+(2*ceil_sqrt(M)+1)*V/(1-abs(m))
    assert abs(M-q*q)<=bound
    assert square_dist(M)<=bound
    if V: stats['positive_variance_gap_cuts']+=1


def upper(n,d,r,h,eps,g):
    M=d-1+r; m=eps/r; V=16*M*h*eps/(g*g)
    return (2*eps+V)/(1-m*m)+(2*ceil_sqrt(M)+1)*V/(1-m)


def main():
    keys=['graphs','atlas_graphs','field_graphs','cuts','unbalanced_cuts','positive_defect_cuts','exact_bipartite_controls','positive_gap_cuts','positive_defect_gap_cuts','unbalanced_gap_cuts','frobenius_improvements','positive_variance_gap_cuts','midband_parameters','global_defect_exclusions','local_defect_exclusions']
    stats=dict.fromkeys(keys,0)
    for raw in nx.graph_atlas_g():
        n=len(raw)
        if n<2 or not nx.is_regular(raw): continue
        if not any(raw.degree(i)>0 for i in raw): continue
        if any(len(set(raw[i])&set(raw[j]))>1 for i,j in combinations(raw,2)): continue
        D=data(raw); stats['graphs']+=1; stats['atlas_graphs']+=1
        for k in range(1,n):
            for T in combinations(range(1,n),k-1): cut(D,{0,*T},stats)
    for p in (2,3,5,7,11,13):
        D=data(projective_incidence(p)); n=D[0]; u=n//2
        stats['graphs']+=1; stats['field_graphs']+=1
        base=set(range(u)); cut(D,base,stats)
        for k in (1,2,3):
            cut(D,base-set(range(k)),stats)
            cut(D,(base-set(range(k)))|set(range(u,u+k)),stats)
    samples=[]
    for j in range(11):
        kappa=F(4*j+5,2); gamma=kappa-2; b=kappa-1
        eps0=gamma*gamma/(256*kappa*b)
        for q in range(1000,10001,137):
            step=8*j+10; off=j*j+2*j+2
            k=(2*q*q+2*q+1+2*off+step)//(2*step)
            d=4*k-j; n=16*k*k+2*k; r=n-1-d*(d-1); M=d-1+r
            assert M==step*k-off
            assert square_dist(M)>=q+1-step
            stats['midband_parameters']+=1
            g=r-d+1-2*ceil_sqrt(n*eps0)
            assert g>0 and eps0<r
            assert square_dist(M)>upper(n,d,r,r,eps0,g)
            stats['global_defect_exclusions']+=1
            h=isqrt((gamma*gamma*d/(64*kappa)).numerator//(gamma*gamma*d/(64*kappa)).denominator)
            g=r-d+1-2*h
            assert g>0 and h<r
            assert square_dist(M)>upper(n,d,r,h,F(h),g)
            stats['local_defect_exclusions']+=1
            if j in (0,1,2) and q==1000: samples.append(dict(j=j,d=d,n=n,M=M,square_distance=square_dist(M),max_same_side_threshold=h,mean_same_side_threshold=str(eps0)))
    assert stats['positive_defect_gap_cuts']>0 and stats['unbalanced_gap_cuts']>0 and stats['frobenius_improvements']>0
    print(json.dumps(dict(stats=stats,samples=samples),sort_keys=True,indent=2))


if __name__=='__main__': main()
