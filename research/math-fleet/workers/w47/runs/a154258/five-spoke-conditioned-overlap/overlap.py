"""Condition the entire square index first, then prove linear-index escape.
Uses replay.py (which independently computes rank budgets for pairs/triples
and singleton histograms) as prerequisite. No floating point arithmetic.
"""
from replay import V, BASES, R, A, subs, F, combinations, prod, lru_cache
import json

def bit_cost(k,h):
    v=2; z=0
    while True:
        c=v//h+(v-2)//h
        if c>=k: return z
        z+=k-c; v*=2

def rank(D,m,B):
    h=2*m*D; lo=0; hi=B//(10*((h-1).bit_length()-1))+1
    while hi-lo>1:
        k=(lo+hi)//2
        if 10*bit_cost(k,h)<B: lo=k
        else: hi=k
    assert 10*bit_cost(lo,h)<B<=10*bit_cost(lo+1,h)
    return lo

rank_rows=[]
for j in (4,5):
    for S in combinations(V,j):
        D=prod(S); t=prod(q-1 for q in S)
        k=rank(D,1,7*t+30); l=rank(D,3,14*t+30)
        R[S]=k+l; rank_rows.append([S,k,l])

def rem(U,S): return tuple(q for q in U if q not in S)
def all_counts():
    return [(a,b,c) for a in range(11) for b in range(6) for c in range(2)]
rows=[]; minima={}; overlap_types={}; aggregate={}
for par in (0,1):
    a=dict(zip(V,(6,11,12,17,19,22,28,31)))
    bases=BASES[:3] if par==0 else BASES[3:]
    assert all(a[q]<=A[b,q] for b in bases for q in V)
    def w(S): return F(R[S],prod(a[q] for q in S))
    @lru_cache(None)
    def L(U):
        if not U:return F(1)
        return L(U[1:])-sum(w(S)*L(rem(U,S)) for S in combinations(U,2) if U[0] in S)
    def full(U):
        return L(U)-sum(w(S)*L(rem(U,S)) for S in subs(U) if len(S)>=3)
    small=min((full(U),U) for j in range(5) for U in combinations(V,j));assert small[0]>0
    mn={k:None for k in all_counts()}; hist=[0]*17; total=0; types={}; comp_min=None
    for U in combinations(V,5):
        H=tuple(S for S in subs(U) if len(S)>=3); costs=[w(S)*L(rem(U,S)) for S in H]; low=L(U)
        assert all(c>0 for c in costs)
        T=rem(V,U); comp=full(T); assert comp>0
        comp_min=comp if comp_min is None else min(comp,comp_min)
        groups={j:sorted((c for S,c in zip(H,costs) if len(S)==j),reverse=True) for j in (3,4,5)}
        for k in mn:
            z=low-sum(sum(groups[j][:n]) for j,n in zip((3,4,5),k)); v=(z,U)
            if mn[k] is None or v<mn[k]:mn[k]=v
        for H3 in combinations(tuple(S for S in H if len(S)==3),3):
            ty=tuple(sorted(len(set(s)&set(t)) for s,t in combinations(H3,2)))+(len(set.intersection(*map(set,H3))),)
            z=low-sum(w(S)*L(rem(U,S)) for S in H3)
            assert z>0
            r=types.setdefault(ty,[0,None]);r[0]+=1;r[1]=z if r[1] is None else min(r[1],z)
        # Exact integer subset costs: denominator divides product of alphabets,
        # because every monomial is a product over disjoint supports.
        den=prod(a[q] for q in U); ints=[low*den,*[c*den for c in costs]]
        assert all(x.denominator==1 for x in ints)
        threshold,*ci=map(int,ints); sums=[0]
        for c in ci:sums += [v+c for v in sums]
        good=[0]*17
        for mask,s in enumerate(sums):
            if s<threshold:good[mask.bit_count()]+=1
        total+=sum(good)
        hist=[x+y for x,y in zip(hist,good)]
        rows.append(dict(parity=par,U=U,den=den,threshold=threshold,costs=ci,good=good,complement=str(comp)))
    assert all(mn[k][0]>0 for k in mn if sum(k)<=4)
    assert mn[(4,0,0)][0]>0 and mn[(3,0,1)][0]>0 and mn[(2,1,1)][0]>0
    minima[str(par)]={str(k):[str(z),U] for k,(z,U) in mn.items()}
    overlap_types[str(par)]={str(k):[n,str(z)] for k,(n,z) in types.items()}
    aggregate[str(par)]=dict(small=[str(small[0]),small[1]],complement=str(comp_min),total=total,hist=hist)
    print('parity',par,'all <=4 vertex full polynomial minimum',small,'complement minimum',comp_min)
    print('overlap types',types)
    for k in ((3,0,0),(0,3,0),(4,0,0),(3,0,1),(2,1,1),(3,1,0),(2,2,0),(5,0,0)):
        print('support counts',k,'worst',mn[k])
    print('all high-pattern census',total,'of',56*65536,'by count',hist)
json.dump(dict(ranks=rank_rows,rows=rows,minima=minima,types=overlap_types,aggregate=aggregate),open('overlap_receipts.json','w'),indent=2)
print('PASS all 56 components per parity, all three higher supports, all four triples, and the mixed fourth/fifth support extensions')
