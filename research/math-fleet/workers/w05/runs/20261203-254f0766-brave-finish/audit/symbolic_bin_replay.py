"""Independent symbolic bin moments, signed missing counts and direct small tests."""
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, isqrt
from pathlib import Path
import hashlib
import json
import sys

HERE=Path(__file__).resolve().parent
DEP=HERE.parent/'resume-departure'
if not DEP.is_dir():
    DEP=HERE.parent/'coin/resume-departure'
sys.path.insert(0,str(DEP))
import symbolic_bin_gate as subject

@cache
def vol(n,k):
    return sum(comb(n,i) for i in range(min(n,k)+1))

@cache
def missing(caps):
    # State (carry,plus,minus) records the signed prefix minus target prefix.
    # Suffix of absolute value <2^r allows only discrepancies zero and one.
    ways={frozenset([(0,0,0),(1,1,0)]):1}
    for cap in caps:
        follow=Counter()
        for group,count in ways.items():
            for bit in range(2):
                reachable=set()
                for carry,pos,neg in group:
                    for sign in (-1,0,1):
                        nxt=2*carry+sign-bit
                        p=pos+(sign==1)
                        m=neg+(sign==-1)
                        if 0<=nxt<=1 and max(p,m)<=cap:
                            reachable.add((nxt,p,m))
                follow[frozenset(reachable)]+=count
        ways=follow
    return sum(count for group,count in ways.items() if not any(c==0 for c,p,m in group))

@cache
def adjacent_popcounts(n):
    """Counts for t,t+1 with 0<=t<2^n-1, using a split at the top bit."""
    if n==0:return Counter()
    smaller=adjacent_popcounts(n-1)
    result=Counter(smaller)
    for (a,b),c in smaller.items():result[a+1,b+1]+=c
    result[n-1,1]+=1
    return result

@cache
def high_pairs(n,m):
    # Leftmost empty high block compared with the zero block.
    out=Counter({(-1,m):1})
    for leading_B in range(3):
        for (a,b),mult in adjacent_popcounts(n).items():
            i=max(-1,m-leading_B-a)
            j=max(-1,m-leading_B-b)
            if i>=0 or j>=0:out[i,j]+=mult
        i=max(-1,m-leading_B-n)
        j=max(-1,m-leading_B-1) if leading_B<2 else -1
        if i>=0 or j>=0:out[i,j]+=1
    return out

@cache
def prefix_order_distributions(n,m,weak):
    """Count ordered tuples (x,i) and (x,i,j) by weights below x."""
    # Read x and each index together from their most significant bits.
    one={(False,0):1}
    two={(False,False,0,0):1}
    for _ in range(n):
        a=Counter()
        b=Counter()
        for (li,wi),count in one.items():
            for x in range(2):
                for i in range(2):
                    if wi+i<=m and (li or i<=x):
                        a[li or i<x,wi+i]+=count
        for (li,lj,wi,wj),count in two.items():
            for x in range(2):
                for i in range(2):
                    if wi+i>m or (not li and i>x):continue
                    for j in range(2):
                        if wj+j<=m and (lj or j<=x):
                            b[li or i<x,lj or j<x,wi+i,wj+j]+=count
        one,two=a,b
    first=Counter()
    second=Counter()
    for (li,wi),c in one.items():
        if weak or li:first[wi]+=c
    for (li,lj,wi,wj),c in two.items():
        if weak or (li and lj):second[wi,wj]+=c
    return first,second

@cache
def moments(s,h,v,w):
    m=h-1
    first=second=0
    if w<v:
        for (a,b),mult in high_pairs(s-v,m).items():
            weight=vol(w,max(a,b))
            first+=mult*weight
            second+=mult*weight*weight
        return first,second
    for (a,b),mult in high_pairs(s-w,m).items():
        n=w-v
        dist1,dist2=prefix_order_distributions(n,m,b>a)
        base=vol(w,a)
        delta=[vol(v,b-i)-vol(v,a-i) for i in range(m+1)]
        t=sum(c*delta[i] for i,c in dist1.items())
        u=sum(c*delta[i]*delta[j] for (i,j),c in dist2.items())
        first+=mult*((1<<n)*base+t)
        second+=mult*((1<<n)*base**2+2*base*t+u)
    return first,second

def direct_sign(caps):
    d=1<<len(caps)
    masks=[]
    for val in range(2*d):
        if all((val>>j).bit_count()<=cap for j,cap in zip(range(len(caps)-1,-1,-1),caps)):
            masks.append(val)
    attained={p-n for p in masks for n in masks if n<d and 0<=p-n<d}
    return d-len(attained)

def direct_moments(s,h,v,w):
    b=1<<s
    D,W=1<<v,1<<w
    E={e for e in range(3*b) if e//b+(e%b).bit_count()<=h-1}
    count=sum(x in E for x in range(-W,0))
    heights={-W:count}
    for a in range(-W,3*b):
        count+=(a+W in E)-(a in E)
        heights[a+1]=count
    weights=[]
    for t in range(-(W//D)-2,3*b//D+1):
        weights.append(max(heights.get(a,0) for a in range(t*D,(t+1)*D+1)))
    return sum(weights),sum(x*x for x in weights)

def small_tests():
    signed=equal=inflat=0
    for v in range(1,9):
        for caps in combinations_with_replacement(range(1,5),v):
            assert missing(caps)==direct_sign(caps)==subject.missing_differences(caps),(v,caps)
            signed+=1
    for s in range(2,10):
        for h in range(2, min(7,s+1)):
            for v in range(1,s):
                for w in range(1,s):
                    a,b=moments(s,h,v,w)
                    assert (a,b)==subject.coverage_moments(s,h,v,w),(s,h,v,w)
                    x,y=direct_moments(s,h,v,w)
                    if w>=v:
                        assert (a,b)==(x,y),(s,h,v,w,a,b,x,y)
                        equal+=1
                    else:
                        assert a>=x and b>=y,(s,h,v,w,a,b,x,y)
                        inflat+=1
    return dict(signedProfiles=signed,exactWideWindowCases=equal,dominatedNarrowWindowCases=inflat)
if __name__=='__main__':
    result=small_tests()
    result['subjectSHA256']=hashlib.sha256((DEP/'symbolic_bin_gate.py').read_bytes()).hexdigest()
    print(result)
    (HERE/'symbolic-small-replay.json').write_text(json.dumps(result,indent=2)+'\n')
