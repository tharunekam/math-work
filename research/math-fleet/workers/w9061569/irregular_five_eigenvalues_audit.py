"""Exact finite regression for the rank-two lattice proof; no large graph claimed."""
import json
from itertools import combinations
from random import Random
import networkx as nx
import sympy as sp

x = sp.Symbol('x')
counts = dict(graph_controls=0, irregular_controls=0, radius_two_checks=0,
              adjacent_walk_checks=0, rank_two_graph_controls=0,
              exact_five_eigenvalue_graph_controls=0, nearest_band_rank_two_controls=[],
              synthetic_unimodular_checks=0, quotient_polynomial_checks=0,
              quarter_gap_checks=0, exact_sparse_gram_checks=0)

def graph_audit(G):
    n = len(G)
    A = sp.Matrix(nx.to_numpy_array(G, dtype=int).tolist())
    I, J = sp.eye(n), sp.ones(n)
    g = list(A * sp.ones(n, 1))
    d = min(g)
    A2, A3 = A*A, A*A*A
    L = J + sp.diag(*[v-1 for v in g]) - A2
    assert all(v in (0,1) for v in L) and all(L[i,i]==0 for i in range(n))
    counts['graph_controls'] += 1
    if max(g) > d: counts['irregular_controls'] += 1
    for i in range(n):
        q = A3[i,i]
        assert 0 <= q <= g[i] and q % 2 == 0
        assert 1+g[i]+sum(A[i,j]*(g[j]-1) for j in range(n))-q <= n
        counts['radius_two_checks'] += 1
    for i,j in combinations(range(n),2):
        if A[i,j]:
            assert A3[i,j] == g[i]+g[j]-1
            counts['adjacent_walk_checks'] += 1
    if max(g) == d: return
    p = sp.Poly(A.charpoly(x).as_expr(), x)
    fac = p.factor_list()[1]
    # Refine all real roots together; highest root isolates Perron exactly.
    ints = p.intervals(eps=sp.Rational(1,10**5))
    (lo,hi),mult = ints[-1]
    if mult != 1: return
    candidates = [f for f,m in fac if f.count_roots(lo,hi) and m==1]
    assert len(candidates)==1
    h = candidates[0]
    if h.degree()!=2: return
    f = p.exquo(h).sqf_part()
    deg = f.degree()
    if deg>3: return
    f *= sp.Poly(x**(3-deg),x)
    _,a,b,c = f.all_coeffs()
    M = A3+a*A2+b*A+c*I
    assert M.rank()==2
    # Product of nonzero eigenvalues equals resultant of h and f.
    prod = sp.resultant(h.as_expr(), f.as_expr(), x)
    assert prod != 0
    assert 2*prod == sp.trace(M)**2-sp.trace(M*M)
    cols = sp.Matrix.hstack(*M.columnspace())
    Gm=cols.T*cols
    Q=Gm.inv()*cols.T*A*cols
    assert A*cols==cols*Q and sp.Poly(Q.charpoly(x).as_expr(),x)==h
    assert M*cols == cols*(Q**3+a*Q**2+b*Q+c*sp.eye(2))
    counts['rank_two_graph_controls']+=1
    if deg==3: counts['exact_five_eigenvalue_graph_controls']+=1
    if n in (d*d+d//2,d*d+d//2+1) and max(g)==d+1:
        counts['nearest_band_rank_two_controls'].append(dict(n=n,d=int(d),distinct=2+deg,principal=str(h.as_expr()),cubic=str(f.as_expr()),graph6=nx.to_graph6_bytes(G,header=False).decode().strip()))

for G in nx.graph_atlas_g():
    if len(G)<2 or not nx.is_connected(G): continue
    if any(len(set(G[u])&set(G[v]))>1 for u,v in combinations(G,2)): continue
    graph_audit(G)
for m in range(2,11):
    graph_audit(nx.windmill_graph(m,3))

rng=Random(552)
# Integral rank-two synthetic cores. These are matrices, not graph realizations.
for _ in range(400):
    n=rng.randrange(4,18); K=rng.randrange(-12,30)
    s=sp.Matrix([1,1]+[rng.randrange(-3,4) for _ in range(n-2)])
    t=sp.Matrix([0,1]+[rng.randrange(-8,9) for _ in range(n-2)])
    W=s.row_join(t); H=sp.Matrix([[K,1],[1,0]])
    M=W*H*W.T
    assert M[:2,:2].det()==-1
    s2=M[:,1]-M[:,0]; t2=M[:,0]-K*s2
    assert s2==s and t2==t
    G=W.T*W
    assert G.det()==sum((s[i]*t[j]-s[j]*t[i])**2 for i,j in combinations(range(n),2))
    assert (H*G).det()==-G.det()
    counts['synthetic_unimodular_checks']+=1
    d,a,r,w=[rng.randrange(-20,21) for _ in range(4)]
    Q=sp.Matrix([[d,r],[1,w]])
    assert (Q**3+a*Q**2-d*Q-a*d*sp.eye(2))[1,0]==d*d+d*(w+a-1)+w*w+a*w+r
    counts['quotient_polynomial_checks']+=1

# Check exact finite version of final quarter-integer gap over a dense rational grid.
for i in range(-100,101):
    alpha=sp.Rational(1,2)+sp.Rational(i,10000)
    for j in range(-10,11):
        e=sp.Rational(j,1000)
        v=2*alpha-alpha**2+e
        assert sp.Rational(2,3)<v<sp.Rational(5,6) and v.q!=1
        counts['quarter_gap_checks']+=1

# Sparse-coordinate norm identities on actual C4-free graphs, with arbitrary
# integer z of small support (no assertion these z arise from annihilators).
for n in range(4,30):
    A=sp.Matrix(nx.to_numpy_array(nx.path_graph(n),dtype=int).tolist())
    d=1; u=A*sp.ones(n,1)-sp.ones(n,1)
    for _ in range(10):
        z=sp.zeros(n,1)
        for v in rng.sample(range(n), min(3,n)): z[v]=rng.randrange(-2,3)
        S=sp.ones(n,1)+z; T=u+A*z-d*z
        assert S.dot(T)==sum(u)+sum(A*z)-d*sum(z)+z.dot(u)+z.dot(A*z)-d*z.dot(z)
        assert T.dot(T)==u.dot(u)+d*d*z.dot(z)+(A*z).dot(A*z)+2*u.dot(A*z)-2*d*u.dot(z)-2*d*z.dot(A*z)
        counts['exact_sparse_gram_checks']+=1
print(json.dumps(counts,sort_keys=True,indent=2))
