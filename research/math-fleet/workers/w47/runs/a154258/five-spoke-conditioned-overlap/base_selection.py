"""W47 adaptive base selection: independent singleton mask and matching certificate.
Uses the verified split rank table (not a new prime-period rank computation).
"""
import json,hashlib
from itertools import combinations,product
from math import prod,isqrt
from fractions import Fraction as F
from collections import Counter,defaultdict
V=(7,11,13,17,19,23,29,31)
BASES=((2,0),(4,0),(0,2),(2,2),(4,2))
raw=open('split_rank_refined_receipt.json','rb').read()
assert hashlib.sha256(raw).hexdigest()=='11bf8105d68bae766591b4eba605216a5f97da9eeef2bf96b4c7aaa3955cb229'
R={tuple(S):r for S,r,_ in json.loads(raw)['ranks']}
assert len(R)==210

def fib(n,p):
    a,b=0,1
    for _ in range(n):a,b=b,(a+b)%p
    return a

def luc(n):
    a,b=2,1
    for _ in range(n):a,b=b,a+b
    return a

def factors(n):
    res=[];d=2
    while d*d<=n:
        if n%d==0:
            res.append(d)
            while n%d==0:n//=d
        d+=1 if d==2 else 2
    if n>1:res.append(n)
    return res

def per(q,p):
    a,b=0,1
    for n in range(1,6*q+1):
        a,b=b,(a+b)%p
        if (a,b)==(0,1):return n
    return None
P={q:sorted(p for p in set(factors(luc(q)))|set(factors(luc(q)**2+3)) if p!=2 and per(q,p) in (2*q,6*q)) for q in V}
assert P[7]==[29,211]

def profiles(q,p,b):
    xs=[fib(b[0]+6*i,p) for i in range(q)]
    ys=[fib(b[1]+6*i,p)**2%p for i in range(q)]
    assert len(set(xs))==q
    hit=defaultdict(int); hist=Counter()
    for x in xs:
        for j,y in enumerate(ys):
            r=(x+y)%p;hit[r]|=1<<j;hist[r]+=1
    return hit,max(hist.values())

def maximal(M):
    M=set(M)|{0}
    return tuple(sorted(x for x in M if not any(x!=y and x&y==x for y in M)))

# Independent exhaustive bit-mask coverage, no use of the preceding average bound for the new improvements.
mat={};old={};checks=[]
for q in V:
    for b in BASES:
        hs=[profiles(q,p,b) for p in P[q]]
        mat[q,b]=[h for h,_ in hs]
        old[q,b]=q-sum(m for _,m in hs)//q
        assert old[q,b]>=dict(zip(V,(6,11,12,17,19,22,28,31)))[q]
        if (q==13 and b[1]==2) or (q==23 and (b[1]==2 or b==(2,0))):
            masks=[maximal(h.values()) for h,_ in hs]
            full=(1<<q)-1;mx=0;count=0
            for tup in product(*masks):
                x=0
                for m in tup:x|=m
                mx=max(mx,x.bit_count());count+=1
                assert x!=full
            checks.append(dict(q=q,base=b,mask_counts=list(map(len,masks)),cases=count,max_covered=mx))

hist=Counter();examples={}
for r,s in product(range(29),range(211)):
    mask=0
    for i,b in enumerate(BASES):
        if mat[7,b][0].get(r,0)|mat[7,b][1].get(s,0)==127:mask|=1<<i
    assert mask.bit_count()<=1
    hist[mask]+=1;examples[mask]=(r,s)
assert sum(hist.values())==6119
print('singleton primes',P)
print('q7 blocked-base histogram',dict(sorted(hist.items())))
print('full alphabet mask checks',checks)

# All pair supports remain permitted. The matching polynomial is exactly degree <=2.
def sub(U):return [S for k in range(len(U)+1) for S in combinations(U,k)]
def rem(U,S):return tuple(q for q in U if q not in S)
def evaluate(a):
    A=dict(zip(V,a))
    def w(S):return F(R[S],prod(A[q] for q in S))
    def L(U):
        E=list(combinations(U,2))
        return 1-sum(map(w,E))+sum(w(e)*w(f) for e,f in combinations(E,2) if not set(e)&set(f))
    def costs(U):return sorted(((w(S)*L(rem(U,S)),S) for S in sub(U) if len(S)>=3),reverse=True)
    def lower(U,k):
        c=costs(U);return L(U)-sum(x for x,_ in c[:k]),U,[S for _,S in c[:k]]
    small=min(lower(U,16) for j in range(5) for U in combinations(V,j))
    comp=min(lower(U,16) for U in combinations(V,3))
    six=min(lower(U,6) for U in combinations(V,5))
    seven=min(lower(U,7) for U in combinations(V,5))
    target=lower((7,13,17,19,23),6)
    assert small[0]>0 and comp[0]>0 and six[0]>0
    hist=[0]*17
    for U in combinations(V,5):
        den=prod(A[q] for q in U);low=L(U)*den;vals=[c*den for c,_ in costs(U)]
        assert low.denominator==1 and all(c.denominator==1 for c in vals)
        for j in range(17):
            if sum(sorted(vals)[:j])>=low:continue
            hist[j]+=sum(sum(xs)<low for xs in combinations(vals,j))
    return dict(alphabet=a,small=small,complement=comp,six=six,seven=seven,target=target,combined6=six[0]*comp[0],combined7=seven[0]*comp[0],hist=hist,total=sum(hist))
E=evaluate((7,11,12,17,19,23,28,31))
O=evaluate((7,11,13,17,19,23,28,31))
assert E['six'][0]==F(10729,650256) and O['seven'][0]==F(583,176111)
for name,z in [('even',E),('odd',O)]:print(name,z)
json.dump(dict(primes=P,q7_hist=hist,q7_examples=examples,mask_checks=checks,even=E,odd=O),open('base_selection_receipt.json','w'),indent=2,default=str)
