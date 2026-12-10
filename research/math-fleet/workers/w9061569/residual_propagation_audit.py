"""Exact arithmetic regression for the residual propagation theorem and construction."""
import json, math, random
from itertools import product
import networkx as nx
import numpy as np
import sympy as sp


def graph_checks():
    count = weights = energies = sharp = irregular = 0
    sharp_examples=[]
    rng=random.Random(55219)
    graphs=nx.graph_atlas_g()+[nx.cycle_graph(n) for n in (8,9,11,15)]
    for G in graphs:
        n=len(G)
        if not n: continue
        A=nx.to_numpy_array(G,dtype=np.int64);P=A@A;g=A.sum(axis=1)
        if np.max(P-np.diag(np.diag(P)))>1:continue
        d,D=int(min(g)),int(max(g));count+=1;irregular+=int(d!=D)
        def check(z):
            nonlocal energies,sharp
            E=int(z@z);y=A@z;Y=int(y@y)
            assert int(z.sum())==0 and E%2==0
            assert 2*d*E-E*E<=2*Y<=2*(D-1)*E+E*E
            assert 2*int(max(abs(y)))<=E
            energies+=1
            if E==2:
                a=int(np.flatnonzero(z==1)[0]);b=int(np.flatnonzero(z==-1)[0])
                assert Y==int(g[a]+g[b]-2*P[a,b]);assert np.array_equal(y,A[:,a]-A[:,b])
                if d>=2 and Y==2*d-2:
                    sharp+=1
                    if len(sharp_examples)<3:sharp_examples.append(dict(n=n,d=d,edges=list(G.edges()),a=a,b=b))
        for i in range(n):
            for j in range(i+1,n):
                z=np.zeros(n,dtype=np.int64);z[i]=1;z[j]=-1;check(z)
        for _ in range(20):
            z=np.array([rng.randrange(-3,4) for _ in range(n)],dtype=np.int64);z[-1]-=z.sum();check(z)
        for ww in (product((-1,0,1),repeat=n) if n<=5 else (tuple(rng.randrange(-2,3) for _ in range(n)) for _ in range(100))):
            w=np.array(ww,dtype=np.int64);u=int(g@w)
            if u%n:continue
            q=u//n;z=A@w-q;check(z);weights+=1
            assert int(z@z)==int(w@P@w)-n*q*q
            assert np.array_equal(A@z,P@w-q*g)
    return dict(graphs=count,irregular=irregular,actual_weight_checks=weights,energy_checks=energies,sharp_lower=sharp,sharp_examples=sharp_examples)


def candidate(b,t):
    k=b-t;n=k*b
    x=np.repeat(np.arange(1,k+1),b);y=np.tile(np.arange(b),k)
    i=x[:,None];j=x[None,:];diff=(y[None,:]-y[:,None])%b
    L0=(i==j)&(diff!=0)
    for a in range(1,t+1):L0|=(i!=j)&(diff==(a*i*j*(j-i))%b)
    L0=L0.astype(np.int64);L=L0.copy();pairs=[]
    for a in range(0,k,2):
        i,j=a+1,a+2
        shifts={v*i*j*(j-i)%b for v in range(1,t+1)}
        s=next(v for v in range(b) if v not in shifts)
        u,v,w,z=a*b,a*b+1,(a+1)*b+s,(a+1)*b+(s+1)%b
        for r,q in ((u,v),(w,z)):assert L[r,q]==1;L[r,q]=L[q,r]=0
        for r,q in ((u,w),(v,z)):assert L[r,q]==0;L[r,q]=L[q,r]=1
        pairs.append((u,v,w,z))
    P0=np.ones((n,n),dtype=np.int64)+(k-1)*np.eye(n,dtype=np.int64)-L0
    P=P0+L0-L
    assert np.array_equal(L,L.T) and np.all(L.sum(axis=1)==n-1-k*(k-1))
    assert np.all(P.sum(axis=1)==k*k) and np.all(np.diag(P)==k)
    assert np.all((P-np.diag(np.diag(P))>=0)&(P-np.diag(np.diag(P))<=1))
    for a in range(k):
        w=(x==a+1).astype(np.int64);assert np.all(P0@w==k)
        y=P@w-k
        assert int(w@P@w)-n==2 and int(y@y)==4
    rng=random.Random(b*100+t);checks=0
    for _ in range(100):
        w=np.array([rng.randrange(-2,3) for _ in range(n)],dtype=np.int64)
        val=2*sum(int(w[a]-w[d])*int(w[b0]-w[c]) for a,b0,c,d in pairs)
        assert val==int(w@(P-P0)@w);checks+=1
    return dict(b=b,t=t,k=k,N=n,fiber_propagation_checks=k,switch_checks=checks)


def gauss_audit():
    # In the squared absolute value of a quadratic exponential sum, count exponents.
    # A constant vector of b coefficients plus b at exponent zero certifies |sum|²=b.
    checks=0
    for b in (3,5,7,11,13,17,19,23):
        for a in range(1,b):
            for c in range(b):
                v=[(a*x*x+c*x)%b for x in range(b)]
                coeff=[0]*b
                for x in v:
                    for y in v:coeff[(x-y)%b]+=1
                assert coeff==[2*b-1]+[b-1]*(b-1)
                checks+=1
    return checks


def large_certificates():
    out=[]
    for c in range(101):
        t=2*c+3;b=int(sp.nextprime((4*t)**4));k=b-t
        r=math.isqrt(b-1)+1;u=math.isqrt(b+(b-1)*r-1)+1;S=t*(1+u)
        assert sp.isprime(b) and k%2==0 and r*r>=b and u*u>=b+(b-1)*r
        assert 3*(k-S-2)>=2*k and 4*k>=3*b
        assert (k+c+1)**2<=k*b<(k+c+3)**2
        assert 4<2*k-2
        out.append(dict(c=c,t=t,b=b,k=k,N=k*b,spectral_upper=S,within_lower=k-S-2,energy=2,second_energy=4,required=2*k-2))
    return out


def main():
    cases=[candidate(b,t) for b,t in ((5,3),(7,3),(11,3),(11,5),(13,3),(13,7),(17,5),(19,3))]
    large=large_certificates()
    minority=0
    for k in range(1,101):
        for p in range(k):
            for m in range(k):
                assert k*abs(p-m)<=k*(p+m)-2*p*m-2*min(p,m)
                minority+=1
    return dict(graph_controls=graph_checks(),small_candidates=cases,gauss_coefficient_checks=gauss_audit(),minority_arithmetic_checks=minority,large_parameters=large,all_passed=True)

if __name__=='__main__':print(json.dumps(main(),indent=2,sort_keys=True))
