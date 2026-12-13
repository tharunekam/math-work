"""Exact rational block-compression audits; scalar profiles are not graph realizations."""
import itertools as it
import json
from fractions import Fraction as F
import networkx as nx
import sympy as sp

C = dict(graphs=0, irregular=0, nearest_band=0, block_traces=0,
         integer_spectrum_graphs=0, spectral_ledgers=0, projected_mass_checks=0,
         compressed_trace_bounds=0, strict_mass_loss=0, rank_profiles=0,
         localized_matrix_controls=0, nonuniform_rank_one_controls=0, two_negative_checks=0,
         one_positive_cubic_checks=0)

def dot(u,v):
    return sum(a*b for a,b in zip(u,v))

def partition(vectors, delta, n):
    bins=[]
    for v in vectors:
        vmax=max(map(abs,v)); assert vmax>0
        cut=delta*vmax/n
        edges=[cut]
        while edges[-1]<=vmax: edges.append(edges[-1]*(1+delta))
        tags=[]
        for x in v:
            if abs(x)<cut: tags.append((0,0)); continue
            k=next(i for i in range(len(edges)-1) if edges[i]<=abs(x)<edges[i+1])
            tags.append((1 if x>0 else -1,k))
        bins.append(tags)
    classes={}
    for i in range(n): classes.setdefault(tuple(v[i] for v in bins),[]).append(i)
    return list(classes.values())

def weight(v, cells):
    return sum((sum(v[i] for i in cell)**2/F(len(cell)) for cell in cells),F(0))/dot(v,v)

def trace_block(M,cells):
    t=sum((F(sum(M[i][j] for i in cell for j in cell),len(cell)) for cell in cells),F(0))
    assert t>=0
    C['block_traces']+=1
    return t

def int_eigenbasis(M):
    H=sp.Matrix(M); poly=H.charpoly(); factors=sp.factor_list(poly.as_expr())[1]
    if any(sp.degree(f)!=1 for f,_ in factors): return None
    out=[]
    x=poly.gen
    for f,m in factors:
        coeff=sp.Poly(f,x).all_coeffs(); lam=-coeff[1]/coeff[0]
        if not lam.is_Integer: return None
        basis=[]
        for w in (H-lam*sp.eye(len(M))).nullspace():
            v=[F(a) for a in w]
            for u in basis:
                c=dot(v,u)/dot(u,u); v=[a-c*b for a,b in zip(v,u)]
            assert dot(v,v)>0
            basis.append(v); out.append((int(lam),v))
        assert len(basis)==m
    assert len(out)==len(M)
    return sorted(out,key=lambda p:(-abs(p[0]),-p[0]))

def spectral_check(M, basis):
    n=len(M); B=max(abs(a) for a,_ in basis)
    for k in sorted({1,min(2,n),min(4,n),n}):
        top=basis[:k]; rest=basis[k:]
        eps=max((abs(a) for a,_ in rest),default=0)
        for delta in (F(1,2),F(1,4)):
            cells=partition([v for _,v in top],delta,n)
            tr=trace_block(M,cells)
            ws=[weight(v,cells) for _,v in basis]
            assert sum(ws)==len(cells)
            assert all(0<=w<=1 for w in ws)
            assert tr==sum(a*w for (a,_),w in zip(basis,ws))
            C['spectral_ledgers']+=1
            for w in ws[:k]:
                assert 1-w<=2*delta**2
                C['projected_mass_checks']+=1
                C['strict_mass_loss']+=int(w<1)
            assert sum(a for a,_ in top)>=-2*B*k*delta**2-eps*len(cells)
            C['compressed_trace_bounds']+=1

def check(G):
    n=len(G)
    if not n:return
    A=nx.to_numpy_array(G,dtype=int); A2=A@A
    deg=A.sum(axis=1); d=int(deg.min())
    if max(deg)>d+1:return
    if any(A2[i,j]>1 for i in range(n) for j in range(n) if i!=j):return
    M=[[1+(d if i==j else 0)-int(A2[i,j]) for j in range(n)] for i in range(n)]
    assert all(0<=x<=1 for row in M for x in row)
    C['graphs']+=1; C['irregular']+=int(max(deg)>d)
    C['nearest_band']+=int(n in (d*d+d//2,d*d+d//2+1))
    # Deterministic, not necessarily spectral partitions on every genuine graph.
    vectors=[[F(1) for _ in range(n)],[F(i+1) for i in range(n)],[F((-1)**i*(i+1)) for i in range(n)]]
    for k in (1,2,3):trace_block(M,partition(vectors[:k],F(1,2),n))
    if n<=25:
        basis=int_eigenbasis(M)
        if basis is not None:
            C['integer_spectrum_graphs']+=1
            spectral_check(M,basis)

for G in nx.graph_atlas_g(): check(G)
for G in [nx.from_graph6_bytes(b'Iu?gqWcCg'),nx.petersen_graph(),nx.heawood_graph(),nx.desargues_graph()]+[nx.cycle_graph(k) for k in range(5,16)]:check(G)
# A localized exact nonnegative matrix control; not asserted to be a graph leave.
for m in (3,7,11):
    n=m+2
    M=[[int(i<m and j<m)+int({i,j}=={m,m+1}) for j in range(n)] for i in range(n)]
    basis=int_eigenbasis(M); assert basis is not None
    spectral_check(M,basis); C['localized_matrix_controls']+=1

# Strict projection loss: positive rank-one matrices with near-equal coordinates.
for n in (5,8,12):
    v=list(range(100,100+n)); M=[[a*b for b in v] for a in v]
    basis=int_eigenbasis(M); assert basis is not None
    before=C['strict_mass_loss']; spectral_check(M,basis)
    assert C['strict_mass_loss']>before
    C['nonuniform_rank_one_controls']+=1

# Exact scalar maxima under x in [-3/2,1] and sum x >= -3/2.
# Quarter grid contains the maximizers of the continuous caps derived in the note.
maxima={}
for r in range(1,7):
    max_s=0
    for xs in it.combinations_with_replacement(range(-6,5),r):
        if sum(xs)<-6:continue
        p=sum(x>0 for x in xs); n=sum(x<0 for x in xs)
        S=F(sum(x*x for x in xs),16)
        assert S<=F(9,4)+F(5,2)*p
        assert S<=p+F(9,4)*n
        max_s=max(max_s,S); C['rank_profiles']+=1
    maxima[str(r)]=str(max_s)
assert maxima=={'1':'9/4','2':'13/4','3':'17/4','4':'13/2','5':'15/2','6':'39/4'}
for x,y in it.product(range(151),repeat=2):
    if x+y<=250:
        assert x*x+y*y<=32500; C['two_negative_checks']+=1
# Exact cubic/tangent margin at z=97/100; grid checks tangent bounds.
for k in range(151):
    x=F(k,100)
    assert x**3>=F(9,5)*x*x-F(108,125)
    C['one_positive_cubic_checks']+=1
z=F(97,100)
margin=F(9,5)*(F(15,4)-z*z)-F(216,125)-z**3-F(19,8)
assert margin>0
print(json.dumps(dict(C,scalar_maxima=maxima,one_positive_margin=str(margin)),sort_keys=True,indent=2))
