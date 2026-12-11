#!/usr/bin/env python3
"""Exact graph/parameter audit of near-maximal leave-clique packing.
Requires networkx. All arithmetic is integral; seed fixed. No root claim.
"""
from collections import Counter
from itertools import combinations
import json, random
import networkx as nx

counts=Counter(); controls=[]; rng=random.Random(552)

def bits(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x^=b

def mask(xs):return sum(1<<x for x in xs)

def graph_rows(G):
    G=nx.convert_node_labels_to_integers(G,ordering='sorted')
    return [mask(G[v]) for v in G]

def setup(rows):
    n=len(rows); ds=[r.bit_count() for r in rows]; d=min(ds)
    leave=[0]*n
    for i in range(n):
        for j in range(i):
            code=(rows[i]&rows[j]).bit_count()
            assert code<=1
            if not code:leave[i]|=1<<j;leave[j]|=1<<i
    for i in range(n):
        assert leave[i].bit_count()==n-1-sum(ds[j]-1 for j in bits(rows[i]))
    return n,ds,d,leave

def internal_missing(T,L):
    t=T.bit_count()
    return (t*(t-1)-sum((L[v]&T).bit_count() for v in bits(T)))//2

def moments(rows,S):
    a=[(r&S).bit_count() for r in rows]
    e=sum(x*(x-1)//2 for x in a)
    R=sum((x-1)*(x-2)//2 for x in a if x>0)
    H=a.count(0)
    return e,R,H,sum(a)

def pair(rows,ds,d,L,T,U,cache):
    t=T.bit_count(); assert U.bit_count()==t and T!=U
    n=len(rows); q=(T&~U).bit_count(); r=t-q
    A=T&~U; B=U&~T; S=T|U
    get=lambda X:cache.setdefault(X,internal_missing(X,L))
    eT,eU,eI=get(T),get(U),get(T&U)
    cross=sum((L[v]&B).bit_count() for v in bits(A))
    e,R,H,deg=moments(rows,S)
    assert e==eT+eU-eI+q*q-cross
    surplus=sum(ds[v]-d for v in bits(S))
    assert n==d*(t+q)+surplus-eT-eU+eI-q*q+cross+R+H
    assert q*(d-q)+surplus+eI+cross+R+H<=n-d*t+eT+eU
    counts['pair_exact_ledgers']+=1
    if r:counts['overlap_pairs']+=1
    if R:counts['positive_higher_collisions']+=1
    if cross:counts['positive_cross_leave']+=1
    if eT or eU:counts['nonclique_pairs']+=1
    if d>=2 and n-d*t+eT+eU<d-1:
        assert q>=d;counts['strict_pair_margin_checks']+=1
        if r:counts['strict_margin_positive_overlap']+=1

def family(rows,ds,d,L,F,E,label):
    n=len(rows);t=n//d;a=t-d;h=n-d*t;c=max(0,a-1)
    C=(a+2)*(a+1)//2*c
    if a<0 or d-h<=(a+2)*E+C+a+1:return
    assert len(set(F))==len(F)
    for S in F:
        assert S.bit_count()==t and internal_missing(S,L)<=E
        e,R,H,deg=moments(rows,S)
        assert n==deg-e+R+H
        assert sum(ds[v]-d for v in bits(S))<=h+e
        counts['single_surplus_checks']+=1
    for T,U in combinations(F,2):
        assert (T&U).bit_count()<=a
    memberships=[0]*n
    for S in F:
        for v in bits(S):memberships[v]+=1
    for v,b in enumerate(memberships):
        s=ds[v]-d;ell=L[v].bit_count();ns=sum(ds[w]-d for w in bits(rows[v]))
        assert 0<=s<=a+1 and b+s<=a+1
        assert ell==d*(a+1-s)+h+s-1-ns
        assert b*(t-1-E)-b*(b-1)//2*c<=ell
        assert ns<=d*(a+1-s-b)+h+s-1-b*(a-1-E)+b*(b-1)//2*c
        counts['membership_checks']+=1
        if b:counts['nonzero_memberships']+=1
        if b and s:counts['surplus_memberships']+=1
        if b+s==a+1:counts['saturated_membership_checks']+=1
        if b and E:counts['positive_defect_budget_memberships']+=1
    D=(a+1)*n-t*len(F)
    assert D==sum(a+1-b for b in memberships)
    assert D>=sum(x-d for x in ds)
    assert D>=((a+1)*n)%t
    counts['family_checks']+=1
    if F:counts['nonempty_family_checks']+=1
    if label!='atlas':controls.append(dict(label=label,n=n,d=d,t=t,a=a,h=h,E=E,sets=len(F),max_membership=max(memberships),deficit=D))

def audit_small(rows):
    n,ds,d,L=setup(rows);counts['atlas_C4_free_graphs']+=1
    cache={}
    for t in range(1,n+1):
        S=[mask(x) for x in combinations(range(n),t)]
        for T,U in combinations(S,2):pair(rows,ds,d,L,T,U,cache)
    if d<2:return
    t=n//d
    for E in range(3):
        F=[mask(x) for x in combinations(range(n),t) if internal_missing(mask(x),L)<=E]
        family(rows,ds,d,L,F,E,'atlas')

def field_graph(q,poly,b):
    def mul(x,y):
        z=0
        while y:
            if y&1:z^=x
            y>>=1;x<<=1
            if x&q:x^=poly
        return z
    labels=list(range(1,q-b+1));d=len(labels);n=d*q
    rows=[0]*n
    for i,x in enumerate(labels):
        for j,z in enumerate(labels):
            for y in range(q):
                v=i*q+y; w=j*q+(y^mul(x,z))
                assert v!=w
                rows[v]|=1<<w
    return rows,[mask(range(i*q,(i+1)*q)) for i in range(d)]

def audit_large(q,poly,b):
    rows,F=field_graph(q,poly,b);n,ds,d,L=setup(rows)
    assert d==q-b and all(x==d for x in ds)
    counts['field_graphs']+=1
    cache={}
    field_pairs=list(combinations(F,2))
    for T,U in rng.sample(field_pairs,min(48,len(field_pairs))):pair(rows,ds,d,L,T,U,cache)
    for i in range(12):
        T=F[i%len(F)];j=(i+1)%len(F)
        v=next(bits(T));w=next(bits(F[j]));U=(T^(1<<v))|(1<<w)
        pair(rows,ds,d,L,T,U,cache)
        V=mask(rng.sample(range(n),q));pair(rows,ds,d,L,T,V,cache)
        counts['field_swap_checks']+=1
    for E in (0,1,2):family(rows,ds,d,L,F,E,f'GF({q}), {b} omitted labels')

for G in nx.graph_atlas_g():
    if not len(G):continue
    rows=graph_rows(G)
    if any((rows[i]&rows[j]).bit_count()>1 for i in range(len(rows)) for j in range(i)):continue
    audit_small(rows)
# A sharp actual residue control: a cubic order-ten graph with exactly
# three disjoint leave triangles, leaving one vertex uncovered.
G=nx.Graph([(0,4),(0,5),(0,8),(1,3),(1,6),(1,7),(2,4),(2,7),(2,9),
            (3,6),(3,9),(4,7),(5,6),(5,8),(8,9)])
rows=graph_rows(G);n,ds,d,L=setup(rows)
F=[mask(S) for S in combinations(range(n),3) if internal_missing(mask(S),L)==0]
assert len(F)==3 and n==10 and d==3
family(rows,ds,d,L,F,0,'Cubic sharp residue control')
assert n-d*len(F)==1
counts['sharp_residue_graph_controls']+=1
for q,poly in ((4,0b111),(8,0b1011),(16,0b10011),(32,0b100101),(64,0b1000011)):
    for b in (1,2,3):
        if q-b>=2:audit_large(q,poly,b)
# Mid-band formulas and full fixed-offset threshold, purely arithmetic.
for m in (31,63,127,255,511,1023,2047,4095,8191):
    for j in range(0,min(20,m-1)):
        d=m-j;t=m+j;a=2*j;c=max(a-1,0)
        for eta in (0,1):
            N=m*m+m//2+eta;h=j*j+m//2+eta
            assert N==d*t+h
            R=m//2+2*j**3+(2*j+1)*eta-j*(m%2)
            assert (a+1)*h==j*t+R
            counts['midband_residue_identities']+=1
            if not 0<=h<d:continue
            E=d//(4*(a+2));C=(a+2)*(a+1)//2*c
            if d-h<=(a+2)*E+C+a+1:continue
            assert t==N//d
            if 0<=R<t:
                assert ((a+1)*N)%t==R and R>0
                M=(a+1)*N//t
                D=(a+1)*N-M*t
                assert D==R
                counts['midband_positive_deficits']+=1
print(json.dumps({'counts':dict(sorted(counts.items())),'field_controls':controls,'scope':'Actual C4-free graphs plus symbolic midband arithmetic; family checks need not enumerate all large near-cliques. No universal forbidden order.'},indent=2))
