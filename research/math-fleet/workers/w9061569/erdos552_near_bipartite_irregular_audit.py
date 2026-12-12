"""Exact rational controls for the irregular near-bipartite leave extension."""
from fractions import Fraction as F
from itertools import combinations
import json
import networkx as nx
from erdos552_near_bipartite_leave_audit import projective_incidence,ceil_sqrt,nearest_parity,square_dist


def sqrt_up(x):
    return F(ceil_sqrt(x*10**12),10**6)


def data(G):
    n=len(G); A=[set(G[i]) for i in range(n)]; deg=list(map(len,A))
    d=min(deg); D=max(deg); t=[g-d for g in deg]
    assert n%2==0 and d>=2 and D>d
    L=[set(range(n))-{i} for i in range(n)]; seen=set()
    for a in A:
        for i,j in combinations(sorted(a),2):
            assert (i,j) not in seen
            seen.add((i,j)); L[i].remove(j); L[j].remove(i)
    r=n-1-d*(d-1); u=[(d-1)*t[i]+sum(t[j] for j in A[i]) for i in range(n)]
    assert all(len(L[i])==r-u[i] for i in range(n))
    assert all(len(L[i])+t[i]<=r for i in range(n))
    return n,d,D,t,A,L,r,u


def control(D,T,stats):
    n,d,Dmax,t,A,L,r,u=D
    if not T or len(T)==n: return
    m=F(2*len(T)-n,n)
    eps=F(sum(sum((i in T)==(j in T) for j in L[i]) for i in range(n)),n)
    ubar=F(sum(u),n)
    assert r*abs(m)<=eps+ubar
    if m:
        stats['unbalanced']+=1
        if len(T)>n//2: T=set(sorted(T)[:n//2])
        else: T=T|set(sorted(set(range(n))-T)[:n//2-len(T)])
    s=[1 if i in T else -1 for i in range(n)]
    assert sum(s)==0
    hrow=[sum(s[i]==s[j] for j in L[i]) for i in range(n)]
    ep=F(sum(hrow),n); h=max(hrow)
    assert ep<=2*eps+ubar
    if m and ep>eps: stats['positive_balance_cost']+=1
    v=[sum(s[j] for j in A[i]) for i in range(n)]
    b=F(sum(v),n); a=F(sum(x*y for x,y in zip(s,v)),n)
    y=[v[i]-a*s[i]-b for i in range(n)]
    assert sum(y)==sum(x*z for x,z in zip(y,s))==0
    V=sum(x*x for x in y)/n
    mu=F(sum(t),n); sig2=F(sum(x*x for x in t),n)
    assert abs(b)<=mu
    M=d-1+r
    uprime=[u[i]-t[i] for i in range(n)]
    uprimebar=F(sum(uprime),n)
    assert uprimebar==(2*d-2)*mu+sig2
    assert M-a*a==uprimebar+2*ep+V+b*b
    assert abs(a)<=sqrt_up(M)
    z=[s[i]*(uprime[i]+2*hrow[i]) for i in range(n)]
    zbar=F(sum(z),n); Z=F(sum(x*x for x in z),n)
    v0=[u[i]+t[i] for i in range(n)]
    lhs=[sum(y[j] for j in L[i])+(r-t[i])*y[i] for i in range(n)]
    rhs=[sum(z[j]-zbar for j in A[i])-a*(z[i]-zbar)+zbar*t[i]+b*v0[i] for i in range(n)]
    assert [x-F(sum(lhs),n) for x in lhs]==[x-F(sum(rhs),n) for x in rhs]
    assert sqrt_up(Z)<=sqrt_up((d-2+Dmax)**2*sig2)+2*sqrt_up(F(sum(x*x for x in hrow),n))+F(1,10**6)
    stats['ledgers']+=1
    if ep==0: stats['bipartite_irregular']+=1
    if b: stats['positive_signed_surplus']+=1
    g=r-d+1-2*min(h,ceil_sqrt(ep*n))-2*(Dmax-d)
    if g<=0: return
    stats['positive_gap']+=1
    if ep: stats['positive_defect_gap']+=1
    if V: stats['positive_variance_gap']+=1
    assert g*V<=sum(x*z for x,z in zip(y,lhs))/n
    normbound=(2*sqrt_up(M)+sqrt_up(sig2))*sqrt_up(Z)+abs(b)*(d+Dmax)*sqrt_up(sig2)
    assert g*g*V<=normbound**2
    # Each side uses the integer (not common parity) lattice; degree parities can differ.
    # The roundings must therefore be adapted: remove the surplus at each row first.
    # The proof in the note uses v - t, which is always congruent to d mod 2.
    vstar=[v[i]-t[i] for i in range(n)]
    assert all((x-d)%2==0 for x in vstar)
    astar=F(sum(x*z for x,z in zip(vstar,s)),n); bstar=F(sum(vstar),n)
    ystar=[vstar[i]-astar*s[i]-bstar for i in range(n)]
    Vs=sum(x*x for x in ystar)/n
    assert abs(astar-a)<=mu
    assert sqrt_up(Vs)<=sqrt_up(V)+sqrt_up(sig2)+F(1,10**6)
    q=(nearest_parity(bstar+astar,d)-nearest_parity(bstar-astar,d))//2
    assert abs(astar-q)<=min(1,Vs)
    assert abs(a-q)<=mu+min(1,Vs)
    bound=uprimebar+2*ep+V+b*b+(2*sqrt_up(M)+mu+1)*(mu+Vs)
    assert square_dist(M)<=abs(M-q*q)<=bound


def main():
    stats=dict.fromkeys(['graphs','atlas','field','ledgers','unbalanced','positive_balance_cost','bipartite_irregular','positive_signed_surplus','positive_gap','positive_defect_gap','positive_variance_gap'],0)
    for G in nx.graph_atlas_g():
        if len(G)<4 or len(G)%2 or min(dict(G.degree()).values())<2 or nx.is_regular(G): continue
        if any(len(set(G[i])&set(G[j]))>1 for i,j in combinations(G,2)):continue
        D=data(G); stats['graphs']+=1;stats['atlas']+=1
        for k in range(1,len(G)):
            for T in combinations(range(1,len(G)),k-1):control(D,{0,*T},stats)
    for p in (2,3,5,7,11,13):
        H=projective_incidence(p); n=len(H); half=n//2
        for k in (1,2):
            G=H.copy()
            for i in range(k):G.add_edge(2*i,2*i+1)
            D=data(G); stats['graphs']+=1;stats['field']+=1
            T=set(range(half));control(D,T,stats)
            control(D,T-{0},stats);control(D,(T-{0})|{half},stats)
    assert stats['bipartite_irregular'] and stats['positive_variance_gap'] and stats['positive_signed_surplus']
    samples=[]
    stats['simultaneous_intervals']=stats['simultaneous_offsets']=0
    for J in range(21):
        delta=F(1,98304*(J+1)**2*(4*J+5)**2)
        for K in (1000,10000,100000,1000000):
            threshold=ceil_sqrt(K)
            for k in range(K,2*K+1):
                if all(8*(J+1)*square_dist((8*j+10)*k-j*j-2*j-2)>=threshold for j in range(J+1)):
                    break
            else: raise AssertionError((J,K,'no simultaneous k'))
            stats['simultaneous_intervals']+=1
            n=16*k*k+2*k
            for j in range(J+1):
                d=4*k-j; r=n-1-d*(d-1); M=d-1+r
                D=(n-1)//(d-1); B=D-d
                assert n>=d*d and B>=0
                # Hypothesis H+epsilon<=delta implies epsilon'<=2delta,
                # mu<=sigma^2<=delta*d/n and h<=r, regardless of cut imbalance.
                g=r-d+1-2*ceil_sqrt(2*n*delta)-2*B
                assert g>0
                sig2=delta*d/n; sig=sqrt_up(sig2); sm=sqrt_up(M)
                norm=(2*sm+sig)*((d-2+D)*sig+2*sqrt_up(2*r*delta))+sig2*(d+D)*sig
                V=(norm/g)**2; Vs=(sqrt_up(V)+sig)**2
                bound=(2*d-1)*sig2+4*delta+V+sig2**2+(2*sm+sig2+1)*(sig2+Vs)
                assert square_dist(M)>bound
                stats['simultaneous_offsets']+=1
            if J in (0,5,20) and K==1000:
                samples.append(dict(J=J,K=K,k=k,N=n,delta=str(delta),min_square_distance=min(square_dist((8*j+10)*k-j*j-2*j-2) for j in range(J+1))))
    print(json.dumps(dict(stats=stats,samples=samples),sort_keys=True,indent=2))

if __name__=='__main__':main()
