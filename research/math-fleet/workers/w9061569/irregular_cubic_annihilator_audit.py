"""Exact small irregular controls; no large-band realizations are claimed."""
import json
from itertools import combinations
from math import gcd, lcm
import networkx as nx
import sympy as S

x=S.Symbol('x')
counts=dict(irregular_controls=0,leave_ledgers=0,quadratic_entry_checks=0,
            rational_perron_controls=0,irrational_perron_controls=0,
            projector_checks=0,cubic_trace_checks=0,positive_rank_one_controls=0,
            irrational_conjugate_controls=0)

def check(G):
    assert len(set(dict(G.degree()).values()))>1
    N=len(G); A=S.Matrix(nx.to_numpy_array(G,dtype=int).tolist()); I=S.eye(N); J=S.ones(N)
    g=list(map(int,A*S.ones(N,1))); A2=A*A; A3=A2*A
    assert all(A2[i,j] in (0,1) for i,j in combinations(range(N),2))
    L=J+S.diag(*[z-1 for z in g])-A2
    assert all(z in (0,1) for z in L) and all(L[i,i]==0 for i in range(N))
    assert sum(L)==N*(N-1)-sum(z*(z-1) for z in g)
    counts['leave_ledgers']+=1
    for a in (0,1):
        Q=A2+a*A
        for i,j in combinations(range(N),2):
            if A[i,j]:
                assert Q[i,j]==a+A2[i,j]
                counts['quadratic_entry_checks']+=1
            elif L[i,j]:
                assert Q[i,j]==0
                counts['quadratic_entry_checks']+=1
    counts['irregular_controls']+=1
    return A,g,A2,A3

def verify(A,g,A2,A3,lam,v,f):
    N=len(g); I=S.eye(N); s=S.Rational(sum(g),N); t=S.trace(A3)/N
    p=S.trace(A2*A2)/(N*s)
    assert p==S.Rational(2*sum(z*z for z in g)-sum(g),sum(g))
    assert all(S.simplify(z)==0 for z in A*v-lam*v)
    assert all(z.is_positive for z in v)
    P=(v*v.T)/(v.dot(v)); assert all(S.simplify(z)==0 for z in P*P-P)
    counts['projector_checks']+=1
    _,a,b,c=f.all_coeffs(); F=A3+a*A2+b*A+c*I; gamma=f.eval(lam)/N
    R=F-N*gamma*P
    d0=S.trace(R)/N; d1=S.trace(A*R)/(N*s)
    assert S.simplify(d0-(t+a*s+c-gamma))==0
    assert S.simplify(d1-(p+a*t/s+b-lam*gamma/s))==0
    assert S.simplify((N-1-lam**2/s)*gamma-(lam**3+a*lam**2-lam*p-a*lam*t/s-a*s-t+lam*d1+d0))==0
    counts['cubic_trace_checks']+=1
    if all(S.simplify(z)==0 for z in R):
        # Primitive positive integer rank-one factorization.
        assert all(z.is_Rational for z in v)
        den=lcm(*[int(z.q) for z in v]); w=[int(z*den) for z in v]
        common=gcd(*w); w=S.Matrix([z//common for z in w])
        mu=F[0,0]/(w[0]**2)
        assert mu.is_Integer and mu>0 and F==mu*w*w.T
        assert max(w)>min(w)
        counts['positive_rank_one_controls']+=1

for G in nx.graph_atlas_g():
    if len(G)<2 or not nx.is_connected(G) or len(set(dict(G.degree()).values()))==1: continue
    ns=[set(G[v]) for v in G]
    if any(len(a&b)>1 for a,b in combinations(ns,2)): continue
    A,g,A2,A3=check(G)
    char=S.Poly(A.charpoly(x).as_expr(),x)
    intervals=char.intervals(eps=S.Rational(1,1000))
    ((lo,hi),_)=intervals[-1]
    if lo!=hi or not lo.is_Integer: continue
    lam=lo; v=(A-lam*S.eye(len(g))).nullspace()[0]
    if all(z<0 for z in v): v=-v
    assert all(z>0 for z in v)
    counts['rational_perron_controls']+=1
    rest=char.exquo(S.Poly(x-lam,x)).sqf_part()
    if rest.degree()<=3: f=rest*S.Poly(x**(3-rest.degree()),x)
    else: f=S.Poly(x**3-2*x+1,x)
    verify(A,g,A2,A3,lam,v,f)

# Windmills have two nonprincipal integer roots + a quadratic Perron factor.
# For nonsquare discriminant the quadratic x^2-1 kills all other roots;
# only the single nonprincipal conjugate remains, a genuine rank-one residual.
for m in range(2,10):
    G=nx.windmill_graph(m,3); A,g,A2,A3=check(G)
    N=len(g); lam=(1+S.sqrt(1+8*m))/2
    v=S.Matrix([lam-1]+[S.Integer(1)]*(N-1))
    if lam.is_Integer:
        counts['rational_perron_controls']+=1
        f=S.Poly((x-(1-lam))*(x*x-1),x)
    else:
        counts['irrational_perron_controls']+=1
        Q=A2-S.eye(N)
        assert Q.rank()==2
        assert (S.Poly(x*x-x-2*m,x).is_irreducible)
        f=S.Poly(x*(x*x-1),x)
        counts['irrational_conjugate_controls']+=1
    verify(A,g,A2,A3,lam,v,f)

print(json.dumps(counts,sort_keys=True,indent=2))
