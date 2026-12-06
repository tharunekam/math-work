"""Independent final certificate verifier: no import from overlap.py.
Prerequisite verify.py checks all rank data for size 2/3 and singleton orbits.
New rank 4/5 bounds checked by direct enumeration of smallest candidates;
polynomials evaluated by listing disjoint pair matchings, not vertex recurrence.
"""
from itertools import combinations
from math import prod
from fractions import Fraction as F
import json,ast
V=(7,11,13,17,19,23,29,31)
a=dict(zip(V,(6,11,12,17,19,22,28,31)))
D=json.load(open('overlap_receipts.json'))
R={ast.literal_eval(k):sum(x[0] for x in v) for k,v in json.load(open('ranks.json')).items()}
assert len(R)==84
# Direct finite check of the logarithmic product bound (strict inequalities).
checked=0;seen=set()
for S,k,l in D['ranks']:
    S=tuple(S);assert S not in seen;seen.add(S)
    d=prod(S);t=prod(q-1 for q in S)
    for m,n,B in ((1,k,7*t+30),(3,l,14*t+30)):
        h=2*m*d
        c=sum((h*(i//2+1)+(-1 if i%2==0 else 1)).bit_length()-1 for i in range(n))
        nxt=(h*(n//2+1)+(-1 if n%2==0 else 1)).bit_length()-1
        assert 10*c<B<=10*(c+nxt)
        checked+=n+1
    R[S]=k+l
assert seen==set(combinations(V,4))|set(combinations(V,5))
print('PASS 252 rank inequalities checked by',checked,'ordered factors')
# Verify exact singleton lower alphabets directly from original factorization.
# verify.py already verifies actual A, but its prior output did not expose A.
# Execute only its independent singleton block with no generators imported.
source=open('verify.py').read(); start=source.index('def factors(n):');end=source.index('# Exhaustively enumerate')
# independently reconstruct requisite helpers (reuse exact definitions in prior verifier)
pre=source[:source.index('# Check rank certificates independently')]
ns={};exec(pre,ns);exec(source[start:end],ns)
assert all(a[q]<=ns['A'][b,q] for b in ns['BASES'] for q in V)
print('PASS all 40 singleton alphabet lower bounds')

def w(S):return F(R[S],prod(a[q] for q in S))
def rem(U,S):return tuple(q for q in U if q not in S)
def L(U):
    edges=list(combinations(U,2));z=F(1)-sum(w(e) for e in edges)
    z+=sum(w(e)*w(f) for e,f in combinations(edges,2) if not set(e)&set(f))
    return z

def full(U):
    return L(U)-sum(w(S)*L(rem(U,S)) for j in range(3,len(U)+1) for S in combinations(U,j))
small=min(full(U) for j in range(5) for U in combinations(V,j));assert small==F(2741,15048)
rows={}; tot=0; hist=[0]*17; min4=None; counts_checked=0;minima={};types={};complement=None
for row in D['rows']:
    par=row['parity']; U=tuple(row['U']);assert par in (0,1) and U in list(combinations(V,5));assert (par,U) not in rows; rows[par,U]=row
    if par==1:
        assert {k:v for k,v in row.items() if k!='parity'}=={k:v for k,v in rows[0,U].items() if k!='parity'}
        continue
    H=[S for j in (3,4,5) for S in combinations(U,j)];den=prod(a[q] for q in U);low=L(U); costs=[w(S)*L(rem(U,S)) for S in H]
    assert den==row['den'] and low*den==row['threshold'] and [c*den for c in costs]==row['costs']
    C=full(rem(V,U));assert C==F(row['complement']);complement=C if complement is None else min(C,complement)
    # Independent direct enumeration by cardinality. Negative monotonicity cuts off sizes >=7.
    ic=row['costs'];threshold=row['threshold'];assert sum(sorted(ic)[:7])>=threshold
    h=[0]*17
    for j in range(7):
        for group in combinations(ic,j):
            h[j]+=sum(group)<threshold;counts_checked+=1
    assert h==row['good'];tot+=sum(h);hist=[x+y for x,y in zip(hist,h)]
    z4=low-sum(sorted(costs,reverse=True)[:4]);assert z4>0;min4=z4 if min4 is None else min(min4,z4)
    # Verify mixed count frontier independently by direct grouping.
    G={j:sorted([c for S,c in zip(H,costs) if len(S)==j],reverse=True) for j in (3,4,5)}
    for i in range(11):
        for j in range(6):
            for k in range(2):
                key=str((i,j,k));val=(low-sum(G[3][:i])-sum(G[4][:j])-sum(G[5][:k]),U)
                if key not in minima or val<minima[key]: minima[key]=val
    for H3 in combinations(H[:10],3):
        e=[set(s) for s in H3]; key=str(tuple(sorted(len(x&y) for x,y in combinations(e,2)))+(len(e[0]&e[1]&e[2]),))
        z=low-sum(w(S)*L(rem(U,S)) for S in H3);assert z>0
        n,m=types.get(key,(0,z));types[key]=(n+1,min(m,z))
assert len(rows)==112 and min4==F(343,15048) and complement==F(79,114)
for par in ('0','1'):
    assert D['aggregate'][par]['total']==tot==448469 and D['aggregate'][par]['hist']==hist
    assert D['minima'][par]=={k:[str(z),list(U)] for k,(z,U) in minima.items()}
    assert D['types'][par]=={k:[n,str(z)] for k,(n,z) in types.items()}
print('PASS',counts_checked,'direct high-pattern sums; all patterns >=7 rejected by seven smallest costs')
print('PASS all 132 count classes, 4 triple overlap classes, 56 five-tuples; 448469 patterns per parity')
print('Minimum four arbitrary higher groups:',min4,'complement:',complement,'combined:',min4*complement)
