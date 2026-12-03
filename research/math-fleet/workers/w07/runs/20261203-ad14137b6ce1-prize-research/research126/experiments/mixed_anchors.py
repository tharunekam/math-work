"""Integer-free smooth-clique search at non-unit anchor gaps.

ABC triples for the seven smallest primes produce complete h lists for
h,h+D units supported on the first five primes and D=13**i * 17**j.
Sample finitely many possible anchor sums s. At each s the graph is exhaustive.
"""
from unit_cliques import abc_triples,cliques,smooth
from fractions import Fraction
from math import gcd
from itertools import combinations
from collections import defaultdict
import json
S=(2,3,5,7,11)
def rough(a):
    for p in S:
        while a%p==0:a//=p
    return a
def normalized_height(ar):
    return max((a.numerator*b.denominator+b.numerator*a.denominator)//gcd(a.numerator*b.denominator,b.numerator*a.denominator) for a,b in combinations(ar,2))
def certify(ar):
    assert all(smooth((a+b).numerator,S) and smooth((a+b).denominator,S) for a,b in combinations(ar,2))
def search():
    triples=abc_triples(S+(13,17),10**12)
    assert len(triples)==1433
    groups=defaultdict(set)
    for a,b,c in triples:
        if rough(c)!=1:continue
        for x,y in ((a,b),(b,a)):
            if rough(x)!=1:continue
            d=rough(y)
            groups[d].add(Fraction(x*d,y))
    for d,hs0 in sorted(groups.items()):
        if d==1 or len(hs0)<4:continue
        hs=sorted(hs0)
        hmax=hs[-1]
        sums={h+d for h in hs}
        for p in S:
            t=1
            while t<=2*hmax+d:
                if t>=d:sums.add(Fraction(t))
                t*=p
        optimum=0; top=[]; attained={}; tested=0
        for s in sorted(sums):
            t=(s-d)/2
            if t<0:continue
            arr=sorted({t,t+d}|{h-t for h in hs if h>=t})
            # Anchor adjacencies all unconditional, but they may also occur in hs.
            pairs=[(z.numerator,z.denominator) for z in arr]
            adj=[0]*len(arr)
            for j,(x,y) in enumerate(pairs):
                for i,(a,b) in enumerate(pairs[:j]):
                    if smooth(x*b+y*a,S):adj[i]|=1<<j;adj[j]|=1<<i
            ar,done,_=cliques(arr,adj,10);assert done
            certify(ar)
            height=normalized_height(ar)
            if len(ar)>optimum: optimum=len(ar);top=[str(z) for z in ar]
            k=len(ar)
            if height>attained.get(k,(0,))[0]:attained[k]=(height,str(s),[str(z) for z in ar])
            tested+=1
        print(json.dumps(dict(gap=d,completeCandidates=len(hs),maxCandidate=str(hmax),anchorSumsSampled=tested,optimum=optimum,example=top,heightByLocalMaximum=attained)),flush=True)
if __name__=='__main__':search()
