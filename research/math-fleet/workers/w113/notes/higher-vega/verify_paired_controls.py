"""Verify the involution, signs and complete quadratic identity on the original Vega16."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json
HERE=Path(__file__).parent
src=(HERE/'source-Erdos128-Vega16.lean').read_bytes()
assert sha256(src).hexdigest()=='7c8663944199cc3efd5fcdd06e3752ea55c8a0c85dd03afe39664673506cd39e'
raw=(HERE/'six-cuts-and-folds.json').read_bytes()
assert sha256(raw).hexdigest()=='7285dde2a30fc356d89c9ac4322c94803600ab2aee9f5fc0e46697a63050f9a7'
rows=json.loads(raw)['rows']
pairs=[(0,5),(1,4),(2,3),(6,7),(8,9),(10,13),(11,12),(14,15)]
edge=lambda i,j:(rows[i]>>j)&1
src_vertex={v:(i,sign) for i,p in enumerate(pairs) for v,sign in zip(p,(1,-1))}
mate={v:u for p in pairs for v,u in (p,p[::-1])}
assert len(src_vertex)==16 and all(mate[mate[v]]==v and mate[v]!=v for v in range(16))
assert all(edge(i,j)==edge(mate[i],mate[j]) for i in range(16) for j in range(16))
physical=Counter();expected=Counter()
def add(tab,i,j,value):tab[tuple(sorted((i,j)))]+=value
for i,j in combinations(range(16),2):
    if not edge(i,j):continue
    a,v=src_vertex[i];b,w=src_vertex[j]
    for ai,co in [(a,1),(8+a,v)]:
        for bj,coef in [(b,1),(8+b,w)]:add(physical,ai,bj,co*coef)
L=[i for i,(a,b) in enumerate(pairs) if edge(a,b)]
B=[]
for i in L:add(expected,i,i,1);add(expected,8+i,8+i,-1)
for j in range(8):
    for i in range(j):
        u,U=pairs[i];v,V=pairs[j]
        a=edge(u,v);b=edge(u,V)
        assert a==edge(U,V) and b==edge(U,v)
        add(expected,i,j,2*(a+b));add(expected,i+8,j+8,2*(a-b))
        if a!=b:B.append((i,j,a-b))
assert all(expected[k]==physical[k] for k in set(expected)|set(physical))
def sign(m,i):return 1 if i==7 or m>>i&1 else -1
def frustrates(m,e):
    i,j,v=e;return sign(m,i)*sign(m,j)*v==1
F=[frozenset(e for e in B if frustrates(m,e)) for m in range(128)]
S=[m for m in range(128) if not any(q<F[m] for q in F)]
C=[(7,2),(64,1),(70,1),(73,1),(79,1),(88,2)]
U=[(2,4,1),(4,5,-1),(2,6,1),(5,6,1)]
assert S==[7,39,66,67,70,71,72,73,76,77,88,120] and L==[0,1,4,6,7]
weighted=[sum(mult for m,mult in C if e in F[m]) for e in B]
assert len(B)==14 and sum(z for _,z in C)==8 and max(weighted)==2 and min(len(set(U)&f) for f in F)==1
assert min(map(len,F))==2 and [m for m,f in enumerate(F) if len(f)==2]==[7,88]
def cost(mask):return sum(edge(i,j) for i,j in combinations(range(16),2) if mask>>i&mask>>j&1)
balanced=list(filter(lambda m:m.bit_count()==8,range(65536)))
assert len(balanced)==12870 and min(map(cost,balanced))==4
for m in (7,88):
    s=sum(1<<(p[0] if sign(m,i)==1 else p[1]) for i,p in enumerate(pairs))
    assert cost(s)==cost(65535^s)==4
print(json.dumps({'original_graph_sha256':sha256(src).hexdigest(),'original_edges':sum(b.bit_count() for b in rows)//2,'paired_edges':L,
'signed_edges':B,'checked_quadratic_monomials':136,'all_quadratic_coefficients_equal':True,'nonzero_combined_polynomial_coefficients':sum(v!=0 for v in expected.values()),
'orientations':128,'undominated_masks':S,'six_mask_multiplicities':C,'frustrated_weight_out_of_eight_per_edge':weighted,'optimum_uniform_edge_correlation':'-1/2','dual_frustrated_cycle':U,
'uniform_balanced_endpoints':len(balanced),'uniform_minimum_unordered':'4/256','attaining_paired_masks':[7,88]},indent=2))
