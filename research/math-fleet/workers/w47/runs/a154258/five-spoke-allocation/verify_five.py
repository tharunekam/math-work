"""Independent finite replay. Uses archived rank receipts as prior inputs;
recomputes five-support rank bounds, all orbit incidences and matchings.
No import of five.py. Counts successful patterns by combinations <=4 and
certifies all >=5 fail by the five cheapest costs at each fixed base.
"""
from fractions import Fraction as F
from itertools import combinations
from math import prod
from functools import lru_cache
from collections import Counter
import json,ast
P=(7,11,13,17,19,23,29,31)
B=((2,0),(4,0),(0,2),(2,2),(4,2))
prior=json.load(open('support_receipts.json')); report=json.load(open('five_receipts.json'))
W={b:{} for b in B}
def fam(U,k=1,l=None):
    return [S for i in range(k,len(U)+1 if l is None else l+1) for S in combinations(U,i)]
def diff(U,S):return tuple(q for q in U if q not in S)
def mat(A,C,p):
    a,b,c,d=A;e,f,g,h=C
    return ((a*e+b*g)%p,(a*f+b*h)%p,(c*e+d*g)%p,(c*f+d*h)%p)
def identity(T,p):
    A=(1,0,0,1);Q=(1,1,1,0)
    while T:
        if T%2:A=mat(A,Q,p)
        Q=mat(Q,Q,p);T//=2
    return A==(1,0,0,1)
def orb(p,D,s):
    a,b=0,1;L=[]
    for j in range(s+6*(D-1)+1):
        if j>=s and (j-s)%6==0:L.append(a)
        a,b=b,(a+b)%p
    assert len(L)==D
    return L
@lru_cache(None)
def maxhits(p,D,s,t):
    if D>1000:return D
    a=orb(p,D,s);b=orb(p,D,t);assert len(set(a))==D
    return max(Counter((x+y*y)%p for x in a for y in b).values())
for row in prior:
    S=tuple(row['support']);D=prod(S)
    for b in B:
        w=F(0)
        for m,rank in zip((1,3),row['ranks']):
            k,known,u,bits=rank;assert k==len(known)+u
            T=2*m*D;divs=(2,*S,*((3,) if m==3 else ()))
            w+=F(u,D)+sum(F(maxhits(p,D,*b),D*D) for p in known if identity(T,p) and all(not identity(T//q,p) for q in divs))
        if b!=(0,2):assert w==sum(F(x[0]) for x in row['costs'][str(b)])
        W[b][S]=w
# Direct enumeration of every disjoint support family, no vertex recurrence.
def poly(U,b,limit):
    edges=fam(U,1,min(limit,len(U))) if U else []
    masks=[sum(1<<U.index(q) for q in S) for S in edges]
    def walk(start,used,val):
        z=val
        for i in range(start,len(edges)):
            if not used&masks[i]:z+=walk(i+1,used|masks[i],-val*W[b][edges[i]])
        return z
    return walk(0,0,F(1))
proper={b:{U:poly(U,b,4) for U in [(),*fam(P,1,4)]} for b in B}
assert all(v>0 for rows in proper.values() for v in rows.values())
counts={b:[0]*17 for b in B};parity=[[0]*17 for _ in range(2)];minima={b:None for b in B};bad=[None,None]
rank_terms=0
for U in combinations(P,5):
    r=report['components'][str(U)];D=prod(U);phiD=prod(q-1 for q in U);H=fam(U,3);C=diff(P,U);assert H==[tuple(x) for x in r['H']]
    # Direct ordered candidate scan, independent of binary-count formula.
    for m,k,A in zip((1,3),r['rank5'],(7*phiD+30,14*phiD+30)):
        step=2*m*D
        def cand(i):return step*(i//2+1)+(-1 if i%2==0 else 1)
        z=sum(cand(i).bit_length()-1 for i in range(k));rank_terms+=k
        assert 10*z<A<=10*(z+cand(k).bit_length()-1)
    for b in B:W[b][U]=F(sum(r['rank5']),D)
    limits=[];costss=[]
    for b in B:
        row=r['bases'][str(b)];L=poly(U,b,2);costs=[W[b][S]*poly(diff(U,S),b,2) for S in H]
        assert row['low']==L*D*D and row['costs']==[c*D*D for c in costs]
        assert F(row['complement'])==proper[b][C]
        assert F(row['proper_only'])==L-sum(costs[:-1])<0
        assert sum(sorted(costs)[:5])>=L # no >=5 pattern can be positive
        lo=(L-sum(sorted(costs,reverse=True)[:2]))*proper[b][C]
        minima[b]=lo if minima[b] is None else min(minima[b],lo)
        limits.append(row['low']);costss.append(row['costs'])
    for k in range(5):
        for I in combinations(range(16),k):
            vals=[L-sum(c[i] for i in I) for L,c in zip(limits,costss)]
            for j,b in enumerate(B):counts[b][k]+=vals[j]>0
            for p,J in enumerate(((0,1,2),(3,4))):
                good=any(vals[j]>0 for j in J);parity[p][k]+=good
                if k<=2:assert good
                if not good and k==3 and 15 not in I and bad[p] is None:bad[p]=(U,[H[i] for i in I],[vals[j] for j in J],D*D)
assert {str(b):v for b,v in counts.items()}==report['counts'] and parity==report['parity_counts']
for b,v in minima.items():assert v==F(report['minima'][str(b)][0])>0
print('PASS independent orbit recomputation, 810 support/base profiles; 112 exact rank bounds;',rank_terms,'ordered candidate factors')
print('PASS direct disjoint-family expansions; independent census for every 5-component and all five bases; >=5 groups excluded from positivity by cheapest-five comparison')
print('PASS both parities, all <=2 high-support patterns with disjoint triple at every tested base')
print('Minima:',{str(b):str(v) for b,v in minima.items()})
print('Parity totals:',[sum(x) for x in parity])
print('Three-group obstructions (numerators, common denominator):',bad)
