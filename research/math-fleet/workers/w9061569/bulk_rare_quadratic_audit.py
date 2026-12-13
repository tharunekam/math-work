#!/usr/bin/env python3
"""Exact checks for bulk/rare quadratic graph ledgers and binary inertia rigidity."""
import itertools, json, random
from collections import Counter
from fractions import Fraction as F
import networkx as nx
import numpy as np
import sympy as sp
from sympy.polys.matrices import DomainMatrix


def inertia(a):
    """Exact rational symmetric congruence elimination; returns (+,-,0)."""
    a = [[F(int(x)) for x in row] for row in a]
    p = m = z = 0
    while a:
        n = len(a)
        i = next((i for i in range(n) if a[i][i]), None)
        if i is not None:
            perm = [i] + [j for j in range(n) if j != i]
            a = [[a[i][j] for j in perm] for i in perm]
            v = a[0][0]
            p += v > 0
            m += v < 0
            a = [[a[i][j] - a[i][0]*a[0][j]/v for j in range(1,n)] for i in range(1,n)]
        else:
            pair = next(((i,j) for i in range(n) for j in range(i+1,n) if a[i][j]), None)
            if pair is None:
                z += n
                break
            i,j = pair
            perm = [i,j] + [k for k in range(n) if k not in pair]
            a = [[a[i][j] for j in perm] for i in perm]
            v = a[0][1]
            p += 1; m += 1
            a = [[a[i][j]-(a[i][0]*a[1][j]+a[i][1]*a[0][j])/v for j in range(2,n)] for i in range(2,n)]
    return p,m,z


def binary_check(q, counts, label):
    q = np.array(q, dtype=np.int64)
    N = len(q)
    pos,neg,zero = inertia(q)
    assert pos+neg+zero == N
    M = int(q.sum(1).max())
    bad = int(np.count_nonzero((np.diag(q)==0)&(q.sum(1)>0)))
    assert bad <= (neg + 2**neg - 1)*M
    counts[label+'_inertia'] += 1
    if neg <= 2:
        counts[label+'_bounded_negative'] += 1
        if bad: counts[label+'_nonzero_hollow'] += 1
    if neg == 0:
        assert not bad
        for i,j in zip(*np.nonzero(q)):
            assert np.array_equal(q[i], q[j])
        counts[label+'_psd_blocks'] += 1
    if np.any(q.sum(1)==0):
        x = q-np.ones_like(q)
        ix = inertia(x)
        if ix[1] == 1:
            assert neg == 0
            counts[label+'_one_negative_completion'] += 1
            if q.any(): counts[label+'_nontrivial_completion'] += 1


def polarity(q):
    pts = [(1,a,b) for a in range(q) for b in range(q)] + [(0,1,a) for a in range(q)] + [(0,0,1)]
    g = nx.Graph(); g.add_nodes_from(range(len(pts)))
    for i,j in itertools.combinations(range(len(pts)),2):
        if sum(a*b for a,b in zip(pts[i],pts[j]))%q==0: g.add_edge(i,j)
    return g


def graph_check(g, counts):
    a = nx.to_numpy_array(g,dtype=np.int64); N=len(a)
    if N<2: return
    deg=a.sum(1); d=int(deg.min()); u=deg-d; a2=a@a
    if d<1 or u.max()>1 or np.any((a2-np.diag(deg))>1): return
    I=np.eye(N,dtype=np.int64); J=np.ones_like(I); q=J+d*I-a2; s=N-d*d; h=int(u.sum()); t=1-u
    assert np.all((q==0)|(q==1)) and np.array_equal(q,q.T)
    rows=q.sum(1); assert np.array_equal(rows,(d+s)-d*u-a@u)
    assert int(rows.sum())==N*(d+s)-(2*d+1)*h
    assert np.array_equal(np.diag(q@q),rows)
    assert np.trace(a2@a2)==N*(2*d*d-d)+(4*d+1)*h
    delta=np.diag(a@q); assert int(delta.sum())==int(deg.sum()-np.trace(a2@a))
    counts['graph_controls']+=1
    if h: counts['irregular_graph_controls']+=1
    if s in (d//2,d//2+1): counts['nearest_band_controls']+=1
    if N<=35: binary_check(q,counts,'graph')
    if h and N<=35 and np.any((u==1)&(rows==0)):
        for i in np.flatnonzero((u==1)&(rows==0)):
            assert np.array_equal(q@a[:,i],t)
            counts['actual_high_isolate_transport']+=1
    # Unit trace polynomial: this equality is independent of its annihilator rank.
    if d>=3:
        for b in (1,d-1,2*d-4):
            c=2*d-3-b; w=c-b; C0=(-4*d+9-w*w)//4
            assert 4*C0==-4*d+9-w*w
            f=(a2-a-b*I)@(a2+a-c*I)
            R=q@q-2*q+w*a+C0*I
            assert np.array_equal(f-R,(N+2)*J-J@q-q@J)
            assert int(np.trace(R))==N*(s+(1-w*w)//4)-(2*d-1)*h
            counts['unit_trace_matrix_checks']+=1
    # General quartic centered identity, exact integer projection N I-J.
    P=N*I-J
    for a3,a2c,a1,a0 in ((4,-d-1,-4*d,d),(1-2*d,-d,2*d*d,3),(0,-2*d+2,1,d*d)):
        f=a2@a2+a3*(a2@a)+a2c*a2+a1*a+a0*I
        R=q@q-a3*(a@q)-(2*d+a2c)*q+(d*a3+a1)*a+(d*d+d*a2c+a0)*I
        assert np.array_equal(P@f@P,P@R@P)
        counts['centered_quartic_checks']+=1
    # General AQ row and column identities used in the centered integrality argument.
    M=a@q
    assert np.array_equal(M.sum(1),(d+s)*(d+u)-d*(a@u)-a2@u)
    assert np.array_equal(M.sum(0),d*(d+s)-d*d*u-d*(a@u)+q@u)
    counts['centered_mean_checks']+=1


def corona(g):
    g=nx.convert_node_labels_to_integers(g); n=len(g); h=g.copy()
    h.add_edges_from((i,i+n) for i in range(n)); return h


def exact_rank(a):
    return int(DomainMatrix.from_Matrix(sp.Matrix(a.tolist())).rank())


def corona_check(base,counts,controls):
    g=corona(base); A=nx.to_numpy_array(g,dtype=np.int64); N=len(A); I=np.eye(N,dtype=np.int64); x=sp.Symbol('x')
    assert not np.any((A@A-np.diag(A.sum(1)))>1)
    base_poly=sp.Matrix(nx.to_numpy_array(base,dtype=np.int64).tolist()).charpoly(x).as_expr()
    fbase=sp.factor_list(base_poly)[1]; expected=1; factors=[]
    for poly,m in fbase:
        assert sp.degree(poly,x)==1
        t=-int(poly.subs(x,0)); f=x*x-t*x-1
        assert sp.Poly(f,x).is_irreducible
        expected*=f**m; factors.append((t,int(m)))
    actual=sp.Matrix(A.tolist()).charpoly(x).as_expr(); assert sp.expand(actual-expected)==0
    top=max(t for t,m in factors); others=[t for t,m in factors if t!=top]; assert len(others)==2
    B=A@A; f=(B-others[0]*A-I)@(B-others[1]*A-I)
    assert exact_rank(f)==2
    counts['actual_three_quadratic_controls']+=1
    controls.append({'order':N,'factor_traces_and_multiplicities':factors,'annihilator_rank':2,'min_degree':int(A.sum(1).min()),'max_degree':int(A.sum(1).max())})


def main():
    C=Counter(); controls=[]
    for g in nx.graph_atlas_g(): graph_check(g,C)
    for g in [nx.petersen_graph(),nx.hoffman_singleton_graph()]+[polarity(q) for q in (2,3,5,7,11)]: graph_check(g,C)
    for g in (nx.petersen_graph(),nx.hoffman_singleton_graph()): corona_check(g,C,controls)
    for n in range(1,5):
        ij=list(itertools.combinations_with_replacement(range(n),2))
        for mask in range(1<<len(ij)):
            q=np.zeros((n,n),dtype=np.int64)
            for k,(i,j) in enumerate(ij): q[i,j]=q[j,i]=(mask>>k)&1
            binary_check(q,C,'binary')
    rng=random.Random(55226)
    for _ in range(1200):
        n=rng.randrange(5,11); q=np.zeros((n,n),dtype=np.int64)
        for i,j in itertools.combinations_with_replacement(range(n),2): q[i,j]=q[j,i]=rng.randrange(2)
        binary_check(q,C,'binary')
    # Construct exact PSD block controls, including many hollow zero rows.
    for sizes in [(1,),(2,3),(4,1,2),(7,3,2),(3,3,3,3)]:
        q=np.zeros((sum(sizes)+3,)*2,dtype=np.int64); p=0
        for k in sizes: q[p:p+k,p:p+k]=1; p+=k
        binary_check(q,C,'constructed')
    for d in [100000,100001,100003,10**6,10**7,10**9,10**12]:
        for s in (d//2,d//2+1):
            N=d*d+s
            for w in range(-501,502,2):
                if abs(w)>296: assert F(d,2)*abs(w)>148*d
                else: assert N*(4*s+1-w*w)-4*(2*d-1)*144*d>144*d*d
                C['finite_rank_budget_checks']+=1
    for B in range(-100,101):
        feasible=max(F(0),F(B,2)-F(1,20))<=min(F(27,100),F(B,2)+F(1,20))
        assert feasible==(B==0); C['integer_pin_checks']+=1
    survivors=[]
    for k in range(1,1921):
        for r in range(-20,21):
            gam2=1+k*(F(r)-F(1,4)); C['rare_limit_parameter_checks']+=1
            if 0<=gam2<=1:
                assert r==0
                if gam2<=F(1,4): survivors.append((k,r,str(gam2)))
    assert survivors==[(3,0,'1/4'),(4,0,'0')]
    assert F(2,3)/4>(1-F(2,3))**2
    # Newton-sum rare pair trace ledgers; real-rootedness is not needed for polynomial identities.
    for c in range(-3,301):
        p=[2,-4]
        for j in range(2,5): p.append(-4*p[-1]+c*p[-2])
        for d in (2,5,100,10**5,10**9):
            assert 2*d*c-(d+c)*p[2]+p[4]==-16*d+256+48*c
            assert 2*d*d-2*d*p[2]+p[4]==2*d*d-2*d*(16+2*c)+256+64*c+2*c*c
            C['rare_pair_newton_checks']+=1
    result={'counts':dict(sorted(C.items())), 'three_quadratic_controls':controls,'rare_limit_survivors_before_codegree':survivors,'passed':True,'scope':'Actual graph identities and exact matrix inertia; synthetic binary matrices and scalar profiles are not Ramsey-band realizations.'}
    print(json.dumps(result,sort_keys=True,indent=2))

if __name__=='__main__': main()
