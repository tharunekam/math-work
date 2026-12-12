#!/usr/bin/env python3
"""Exact finite audit for the connected midband prescribed leave. No graph realization claimed."""
from fractions import Fraction as F
from math import isqrt, factorial, gcd
import random, json

P=241
q=15
n=2*q*P
d=8*q
N=2*n
z=4
c=3*q-z*z
e=z*z-q

def arctan_bounds(inv, terms):
    s=sum((F((-1)**j,(2*j+1)*inv**(2*j+1)) for j in range(terms)),F(0))
    t=s+F((-1)**terms,(2*terms+1)*inv**(2*terms+1))
    return min(s,t),max(s,t)

def pi_bounds():
    a,b=arctan_bounds(5,20);u,v=arctan_bounds(239,8)
    return 16*a-4*v,16*b-4*u

# Machin's identity and alternating Taylor bounds; the fixed rational pi
# approximation has error < 10^-19, so each scaled cosine interval below
# has radius 2 in units of 10^-8.
scale=10**8
pi0=F(314159265358979323846,10**20)
plo,phi=pi_bounds()
assert pi0-F(1,10**19)<plo<phi<pi0+F(1,10**19)
assert F(22,7)**24/factorial(24)<F(1,10**10)

def cosine_table(n):
    out=[]
    for i in range(n//2+1):
        x=2*pi0*i/n
        u=x*x
        term=F(1); v=term
        for j in range(1,12):
            term *= -u/F((2*j-1)*(2*j))
            v += term
        out.append((v*scale).__floor__())
    return out+[out[n-i] for i in range(n//2+1,n)]

def gen(seed):
    rng=random.Random(seed); S=set()
    # For each non-self-inverse quotient residue take two lifts, and their inverses.
    for a in range(1,q):
        for b in rng.sample(range(P),2):
            S.add((a,b));S.add((-a%(2*q),-b%P))
    for a,k in [(0,c+1),(q,e+1)]:
        for b in rng.sample(range(1,(P+1)//2), k//2):
            S.add((a,b));S.add((a,-b%P))
    S.add((q,0))
    assert (0,0) not in S and len(S)==6*q-1
    assert all((-a%(2*q),-b%P) in S for a,b in S)
    return sorted(S)

# Pairing the group characters gives one cyclic character index i, using
# exponent u*a/(2q)+v*b/P. Exact arithmetic is used for the final certificate.
tab=cosine_table(n)
for seed in range(20):
    S=gen(seed)
    maximum=-10**30; minimum=10**30; at=None
    for u in range(2*q):
        for v in range(P):
            if not (u or v): continue
            x=sum(tab[(u*a*P+v*b*(2*q))%n] for a,b in S)
            if x>maximum: maximum=x;at=(u,v)
            minimum=min(minimum,x)
    # Q on 1-perp is d-2(lambda+1), and require >= d/3.
    upper=maximum+2*len(S)
    if 3*(d*scale-2*(upper+scale))>=d*scale: break
else: raise AssertionError('no finite spectral certificate found')
assert len(S)==89 and (d,N,n)==(120,14460,7230)
counts=[sum(a==i for a,b in S)+(i==0) for i in range(2*q)]
assert counts==[2+c if i==0 else 2+e if i==q else 2 for i in range(2*q)]
assert (2*q)%P and (c-e)%P and (6*q)%P
assert n%4==2 and d%9 in [3,6] and 2*q%2==0
assert 2*(6*q)-1==N-1-d*(d-1)
assert 4*z*z==d-2*(c-e)
assert q*2*z==d # trace-zero rational nonsymmetric root in this first instance
# Check arithmetic ledger over infinite progression, including correct parity,
# v3(d)=1 and projected quotient invertibility. For large q choose even z
# within four of sqrt(q+1) and avoid z^2=2q mod 241.
large=0
for k in range(1,202,2):
    if k%3==0: continue
    p=P**k; Q=(p-1)//16; D=8*Q; M=2*Q*p; NN=2*M
    Z=isqrt(Q+1)
    if Z*Z<Q+1: Z+=1
    if Z%2: Z+=1
    if (Z*Z-2*Q)%P==0: Z+=2
    assert (Z*Z-2*Q)%P
    C=3*Q-Z*Z; E=Z*Z-Q
    assert p==16*Q+1 and Q%2==1 and M%4==2 and D%9 in [3,6]
    assert NN==D*D+D//2 and C+E==2*Q and C%2==E%2==1
    assert min(C,E)>0 and C+1<p and E+1<p
    assert 0<C-E<=2*Q and (C-E)%P and (2*Q)%P and (6*Q)%P
    assert D-2*(C-E)==4*Z*Z
    large+=1
# Genuine controls: K2 and C8, with exact twin-fiber eigenspaces.
import networkx as nx
import sympy as sp
controls=[]
for G in list(nx.graph_atlas_g())+[nx.cycle_graph(i) for i in range(8,19)]+[nx.petersen_graph()]:
    if len(G)<2 or not nx.is_connected(G): continue
    A=sp.Matrix(nx.to_numpy_array(G,dtype=int).tolist()); P0=A*A
    if any(P0[i,j]>1 for i in range(len(G)) for j in range(i)): continue
    L=sp.diag(*[int(G.degree(i))-1 for i in range(len(G))])+sp.ones(len(G))-P0
    assert L==L.T and all(L[i,i]==0 for i in range(len(G)))
    if len(set(dict(G.degree()).values()))!=1: continue
    groups={}
    for i in range(len(G)):
        key=tuple((L+sp.eye(len(G))).row(i))
        groups.setdefault(key,[]).append(i)
    if not all(len(v)==2 for v in groups.values()): continue
    reps=[v[0] for v in groups.values()]
    H=L.extract(reps,reps)
    if (H+sp.eye(len(reps))).det()==0: continue
    assert len((L+sp.eye(len(G))).nullspace())==len(reps)
    controls.append({'graph6':nx.to_graph6_bytes(G,header=False).decode().strip(),'degree':G.degree(0),'pairs':len(reps)})
print(json.dumps({'seed':seed,'d':d,'N':N,'base_order':n,'base_degree':len(S),'generators':S,'nonprincipal_upper_scaled':upper,'nonprincipal_lower_scaled':minimum-2*len(S),'scale':scale,'upper_character':at,'quotient_counts':counts,'fiber_contrast_dimension':n,'infinite_parameter_checks':large,'genuine_graph_controls':controls,'passed':True},indent=2))
