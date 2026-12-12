"""Exact replay of the shifted-leave rank/inertia inequalities.
Run: python erdos552_shifted_leave_rank_audit.py
Requires networkx, numpy. All theorem assertions use integer/Fraction arithmetic;
no floating point eigenvalues or numerical rank thresholds. For large field graphs,
use exact additive-character blocks of the actual adjacency matrix.
"""
import itertools as it
import json
from collections import Counter
from fractions import Fraction as Q
import networkx as nx
import numpy as np

counts=Counter()
examples={}

def inertia(rows):
    """Rational symmetric congruence; handles zero diagonal pivots exactly."""
    M=[list(map(Q,row)) for row in rows]; p=q=0
    while M:
        n=len(M)
        i=next((i for i in range(n) if M[i][i]),None)
        if i is not None:
            a=M[i][i]; p+=a>0; q+=a<0
            R=[j for j in range(n) if j!=i]
            M=[[M[j][k]-M[j][i]*M[i][k]/a for k in R] for j in R]
            continue
        pair=next(((i,j) for i in range(n) for j in range(i+1,n) if M[i][j]),None)
        if pair is None: return p,q,n
        i,j=pair; a=M[i][j]; p+=1; q+=1
        R=[k for k in range(n) if k not in pair]
        M=[[M[k][l]-(M[k][i]*M[j][l]+M[k][j]*M[i][l])/a for l in R] for k in R]
    return p,q,0

def finite_ledger(n,d,D,ell,t,p,q,z):
    assert p+q+z==n
    a=D+t-1; S=max(a,max(ell)+t); R=p+q
    F=sum(abs(e-t*(D-1)) for e in ell)
    b1=S*(a*R-t*n)+2*S*(S-a)
    b2=a*(a*p-t*n)+S*S*q+(S*S-a*a)
    b3=(a+S)*(a*p-t*n)+S*(S-a)+(S*S-a*a)
    assert F<=b1 and F<=b2 and F<=b3, (n,d,D,t,p,q,z,F,b1,b2,b3)
    counts['rank_inertia_ledgers']+=1
    counts['positive_dispersion_ledgers']+=F>0
    counts['positive_nullity_ledgers']+=z>0
    counts['positive_negative_inertia_ledgers']+=q>0
    counts['tight_rank_bound']+=F==b1
    counts['tight_positive_bound']+=F==b3
    # Strict improvement of the integer-rounded rank bound over the trace-only
    # bound R >= tn/a - (S-a)/a (one exceptional positive eigenvalue).
    if a>0:
        lo=Q(t*n,a)+Q(F,S*a)-Q(2*(S-a),a)
        baseline=Q(t*n-(S-a),a)
        ceil=lambda x: -((-x.numerator)//x.denominator)
        if ceil(lo)>ceil(baseline):
            counts['strict_rank_over_trace_bound']+=1
            examples.setdefault('strict_rank_over_trace',{'n':n,'d':d,'D':D,'t':t,'rank':R,'p':p,'q':q,'F':F,'S':S,'new_lower':str(lo),'trace_lower':str(baseline)})
    return F

def audit_graph(G):
    n=len(G)
    if n<2:return
    A=nx.to_numpy_array(G,dtype=np.int64); g=A.sum(axis=1); d=int(min(g));D=int(max(g))
    if d<1:return
    P=A@A
    if np.any((P-np.diag(g))>1):return
    B=np.diag(g)+np.ones((n,n),dtype=np.int64)-P
    assert np.all((B==0)|(B==1)) and np.all(B.diagonal()==1)
    ell=[int(x)-1 for x in B.sum(axis=1)]
    assert all(ell[i]==n-1-sum(int(g[j])-1 for j in range(n) if A[i,j]) for i in range(n))
    r=[int(x)-d for x in g]; H=D-d; mu=Q(sum(r),n); x=[Q(v)-mu for v in r]
    var=sum(v*v for v in x)/n
    assert var<=Q(H*H,4)
    Ax=[sum(x[j] for j in range(n) if A[i,j]) for i in range(n)]
    S1=max(D,max(ell)+1)
    assert sum(v*v for v in Ax)<=(D+S1)*sum(v*v for v in x)
    counts['actual_graphs']+=1
    counts['irregular_graphs']+=D>d
    counts['connected_leave_graphs']+=nx.is_connected(nx.from_numpy_array(B-np.eye(n,dtype=np.int64)))
    for t in range(1,7):
        M=B+(t-1)*np.eye(n,dtype=np.int64)
        p,q,z=inertia(M.tolist())
        F=finite_ledger(n,d,D,ell,t,p,q,z)
        for j in range(5):
            b=Q(4*j+3,2)
            disp=sum(abs(Q(v)+mu-(b-t)) for v in r)/n
            assert disp>=Q(3,8)
            counts['actual_integral_dispersion_ledgers']+=1
            bd=1+Q(n-d*d,d)
            for i in range(n):
                assert ell[i]-t*(D-1)==d*(bd-t-r[i]-mu)+(1-mu)*r[i]-Ax[i]-t*H+t-1
            deficit=Q(3*d,8)-abs(d*(bd-b))-H*(H+1)-t*H-(t-1)-Q(F,n)
            assert deficit<=0 or deficit*deficit<=(D+S1)*var
            counts['finite_error_ledgers']+=1
            if n==(d+j)**2+(d+j)//2 or n==(d+j)**2+(d+j)//2+1:
                counts['actual_midband_ledgers']+=1
                counts['irregular_midband_ledgers']+=D>d
                if D>d and d>=2 and t==1:examples.setdefault('irregular_midband',{'n':n,'d':d,'D':D,'edges':[list(e) for e in G.edges],'rank':p+q,'p':p,'q':q,'F':F})
        if z>0 and D>d and d>=2:
            examples.setdefault('irregular_negative_integer_leave_eigenvalue',{'n':n,'d':d,'D':D,'shift':t,'nullity':z,'p':p,'q':q,'edges':[list(e) for e in G.edges]})

# All suitable atlas graphs and known positive cubic controls.
for G in nx.graph_atlas_g():audit_graph(G)
for G in [nx.petersen_graph(),nx.dodecahedral_graph(),nx.heawood_graph(),nx.cycle_graph(5),nx.cycle_graph(6),nx.cycle_graph(8),nx.cycle_graph(10),nx.Graph([(0,4),(0,5),(0,8),(1,3),(1,6),(1,7),(2,4),(2,7),(2,9),(3,6),(3,9),(4,7),(5,6),(5,8),(8,9)])]:audit_graph(G)

# Exact field-graph character decomposition, not floating spectral arithmetic.
def mul(a,b,q,mod):
    z=0
    while b:
        if b&1:z^=a
        b>>=1;a<<=1
        if a&q:a^=mod
    return z

for q,mod in [(4,7),(8,11),(16,19),(32,37)]:
    for d in [q-1,q-2,max(2,q-3)]:
        n=d*q
        # Verify original codegrees directly from differences in the labels.
        shift=[[mul(i+1,j+1,q,mod) for j in range(d)] for i in range(d)]
        assert all(shift[i][i] for i in range(d))
        for i in range(d):
            for j in range(i+1,d):
                vals=[shift[i][k]^shift[j][k] for k in range(d)]
                assert len(set(vals))==d
                counts['field_codegree_injections']+=1
        ell=[n-1-d*(d-1)]*n
        for t in range(1,5):
            p=neg=z=0
            for c in range(q):
                A=np.array([[(-1)**((c&shift[i][j]).bit_count()%2) for j in range(d)] for i in range(d)],dtype=np.int64)
                M=(d+t-1)*np.eye(d,dtype=np.int64)-A@A
                if c==0:M+=q*np.ones((d,d),dtype=np.int64)
                pp,nn,zz=inertia(M.tolist());p+=pp;neg+=nn;z+=zz
                counts['exact_field_character_blocks']+=1
            finite_ledger(n,d,d,ell,t,p,neg,z)
            counts['actual_field_shift_ledgers']+=1
            if z>0:examples.setdefault('field_high_multiplicity_control',{'n':n,'d':d,'t':t,'p':p,'q':neg,'nullity':z})
        counts['actual_field_graphs']+=1

# Exact arbitrary integral distributions: include translations and reflections.
for n in range(1,10):
    for a,b,c in it.product(range(n+1),repeat=3):
        if a+b+c>n:continue
        vals=[-1]*a+[0]*b+[1]*c+[2]*(n-a-b-c)
        mu=Q(sum(vals),n)
        for h in [Q(-3,2),Q(-1,2),Q(1,2),Q(3,2),Q(5,2)]:
            v=sum(abs(Q(x)+mu-h) for x in vals)/n
            assert v>=Q(3,8)
            counts['integral_distribution_ledgers']+=1
            counts['sharp_integral_distributions']+=v==Q(3,8)
assert sum(abs(Q(x)+Q(1,4)-Q(1,2)) for x in [0,0,0,1])/4==Q(3,8)

# Explicit nearest-band finite threshold: all these are arithmetic checks,
# not asserted graph realizations. Uniform H<=1, so F/n>=d/3 at d>=1024.
for d in list(range(1024,4097))+[10**k for k in range(4,13)]:
    for eta in [0,1]:
        n=d*d+d//2+eta
        assert (n-1)//(d-1)<=d+1
        s=Q(3*d,2)+1; D=d+1
        a=Q(d,24)-4
        assert a>=0 and a*a>=Q(D+s,4)
        assert s*D<=Q(8*d*d,5) and s<=2*d and D*(D+s)<=Q(8*d*d,3)
        assert Q(n*d,3)/(s*D)+Q(n,D)-Q(2*(s-d),d)>=Q(6*d,5)
        # Safe universal error upper bound 8*d^2, denominator at least d^2.
        assert Q(n,D)+Q(n*d,3)/(D*(D+s))-8>=Q(11*d,10)
        counts['explicit_threshold_profiles']+=1
assert counts['irregular_midband_ledgers'] and counts['positive_nullity_ledgers'] and counts['strict_rank_over_trace_bound'] and counts['sharp_integral_distributions']
print(json.dumps({'counts':dict(sorted(counts.items())), 'examples':examples},sort_keys=True,indent=2))
