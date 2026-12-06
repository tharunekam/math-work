"""Independent replay of split rank certificates: recurrence Lucas, segmented numpy sieve, block gcd, direct pair matchings."""
from itertools import combinations
from math import prod,gcd,isqrt
from functools import lru_cache
from fractions import Fraction as F
import json
import numpy as np
from sympy import primerange
V=(7,11,13,17,19,23,29,31)
A=dict(zip(V,(6,11,12,17,19,22,28,31)))
D=json.load(open('split_rank_refined_receipt.json'))
@lru_cache(None)
def luc(n):
    a,b=2,1
    for _ in range(n):a,b=b,a+b
    return a

def primitive(S,m):
    a,b=1,1
    for i in range(len(S)+1):
        for T in combinations(S,i):
            if (len(S)-i)%2:b*=luc(m*prod(T))
            else:a*=luc(m*prod(T))
    q,r=divmod(a,b);assert r==0;return q

@lru_cache(None)
def trial_primes(n):return tuple(int(p) for p in primerange(2,n+1))

def segment(h,J,limit=None):
    # independent arithmetic-progression sieve using numpy slicing and extended Euclid via pow
    js=np.arange(1,J+1,dtype=np.int64)
    residue=(h*js+1)%5
    good=(residue==1)|(residue==4)
    for p in trial_primes(isqrt(h*J+1) if limit is None else limit):
        if h%p==0 or p==5:continue
        j=(-pow(h,-1,p))%p
        first=j if j else p
        if first<=J:good[first-1::p]=False
        k,r=divmod(p-1,h)
        if not r and 1<=k<=J and p%5 in (1,4):good[k-1]=True
    return (h*js[good]+1).tolist()

R={};seen=set();checks=0;wheel=0;candidate_checks=0;gcd_blocks=0
for S,ranks,rows in D['ranks']:
    S=tuple(S);assert S not in seen;seen.add(S);d=prod(S);phi=prod(q-1 for q in S)
    exact=len(S)<=3 or (len(S)==4 and set(S)<=set((7,13,19,23,29)))
    if exact:
        N2=primitive(S,1);N6,rem=divmod(primitive(S,3),N2);assert rem==0
        rsum=0
        for m,N,row in zip((1,3),(N2,N6),rows):
            rank,found,k,last,bits=row;h=2*m*d;J=100000
            assert last>h*J+1 and (last-1)%h==0
            candidates=segment(h,(last-1)//h)
            assert candidates[-1]==last
            small=[p for p in candidates if p<=h*J+1]
            tail=[p for p in candidates if p>h*J+1]
            assert len(tail)==k+1 and len(found)+k==rank and found==sorted(set(found))
            assert all(p in small and N%p==0 for p in found)
            for p in found:
                while N%p==0:N//=p
            assert N.bit_length()==bits
            # prove every possible exact-period prime through the cutoff has been removed;
            # grouping candidates in products is independent of the generator's trial divisions.
            for i in range(0,len(small),256):
                assert gcd(N,prod(small[i:i+256]))==1;gcd_blocks+=1
            z=prod(tail[:-1]);assert z<=N<z*last
            rsum+=rank;checks+=1;candidate_checks+=len(candidates)
        assert rsum==ranks
    else:
        for m,k,B in zip((1,3),rows,(7*phi+30,14*phi+30)):
            h=2*m*d;assert h>997
            J=20*(B//(10*(h.bit_length()-1))+1)
            candidates=segment(h,J,997);assert len(candidates)>k
            # direct product lower estimate using the first k+1 wheel survivors
            c=sum(x.bit_length()-1 for x in candidates[:k]);nxt=candidates[k].bit_length()-1
            assert 10*c<B<=10*(c+nxt)
            wheel+=1;candidate_checks+=k+1
        assert sum(rows)==ranks
    R[S]=ranks
assert len(seen)==210 and checks==178 and wheel==242
print('PASS',checks,'exact quotient bounds,',wheel,'wheel bounds;',candidate_checks,'ordered candidates;',gcd_blocks,'gcd blocks',flush=True)
# Independent singleton alphabets via archived exact verifier code.
source=open('verify.py').read(); ns={};exec(source[:source.index('# Check rank certificates independently')],ns);exec(source[source.index('def factors(n):'):source.index('# Exhaustively enumerate')],ns)
assert all(A[q]<=ns['A'][b,q] for q in V for b in ns['BASES'])
print('PASS 40 independent singleton alphabet checks',flush=True)

def w(S):return F(R[S],prod(A[q] for q in S))
def rem(U,S):return tuple(q for q in U if q not in S)
def L(U):
    E=list(combinations(U,2))
    return 1-sum(w(e) for e in E)+sum(w(e)*w(f) for e,f in combinations(E,2) if not set(e)&set(f))
def full(U):return L(U)-sum(w(S)*L(rem(U,S)) for j in range(3,len(U)+1) for S in combinations(U,j))
small=min(full(U) for j in range(5) for U in combinations(V,j));assert small==F(6335,26928)
comp=min(full(U) for U in combinations(V,3));assert comp==F(293,418)
mins=[None]*17;hist=[0]*17;patterns=0
for row in D['rows']:
    U=tuple(row['U']); H=[S for j in (3,4,5) for S in combinations(U,j)];den=prod(A[q] for q in U)
    low=L(U); costs=[w(S)*L(rem(U,S)) for S in H]
    assert den==row['den'] and low*den==row['threshold'] and [c*den for c in costs]==row['costs']
    z=sorted(costs,reverse=True);cc=sorted(row['costs']);good=[0]*17
    for i in range(17):
        v=(low-sum(z[:i]),U)
        if mins[i] is None or v<mins[i]:mins[i]=v
        if sum(cc[:i])>=row['threshold']:continue
        for group in combinations(row['costs'],i):
            good[i]+=sum(group)<row['threshold'];patterns+=1
    assert good==row['good'];hist=[x+y for x,y in zip(hist,good)]
assert hist==D['hist'] and sum(hist)==D['total']==752274
assert [[str(z),list(U)] for z,U in mins]==D['minima']
assert mins[5][0]==F(2815,255816)>0
U=(7,13,19,23,29);H=((7,13,23),(7,13,29),(7,23,29),(7,13,19),(7,19,23));target=L(U)-sum(w(S)*L(rem(U,S)) for S in H)
assert target==F(2881,120384)==F(D['target'])
print('PASS',patterns,'independent exact high-pattern sums; total',sum(hist),'per parity; all <=5 high supports')
print('Minimum five-group escape:',mins[5],'complement:',comp,'combined:',mins[5][0]*comp,'old target:',target)
