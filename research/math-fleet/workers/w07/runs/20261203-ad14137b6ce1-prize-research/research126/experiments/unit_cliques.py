"""Exhaustive smooth-ABC candidates, followed by color-bounded clique search.

Usage: python unit_cliques.py 24 2,3,5,7,11
An anchor pair is 0,1; the remaining rational x have x and 1+x S-smooth.
The ABC search is exhaustive up to max(A,B,A+B)<=10**power.
"""
from itertools import product, combinations
from fractions import Fraction
from functools import lru_cache
from math import gcd
from time import monotonic
import sys, json

def abc_triples(primes,B):
    k=len(primes)
    @lru_cache(None)
    def seq(mask):
        if not mask:return (1,)
        bit=mask & -mask
        p=primes[bit.bit_length()-1]
        values=[]
        for a in seq(mask^bit):
            t=a*p
            while t<=B:
                values.append(t)
                t*=p
        return tuple(sorted(values))
    def s_support(v,mask):
        if v<=0 or v>B:return False
        for i,p in enumerate(primes):
            if mask>>i&1:
                if v%p:return False
                while v%p==0:v//=p
        return v==1
    triples=set()
    for assigned in product(range(4),repeat=k):
        masks=[sum(1<<i for i,v in enumerate(assigned) if v==s) for s in range(3)]
        if masks[0]>masks[1]:continue
        # avoid building the most expensive list; ties sorted by product of log-p roughly.
        ii=sorted(range(3),key=lambda i:(masks[i].bit_count(),-sum(p for j,p in enumerate(primes) if masks[i]>>j&1)))
        i,j,h=ii
        for a in seq(masks[i]):
            for b in seq(masks[j]):
                c=a+b if h==2 else ((a if i==2 else b)-(b if i==2 else a))
                if s_support(c,masks[h]):
                    vals=[0]*3; vals[i]=a;vals[j]=b;vals[h]=c
                    triples.add(tuple(sorted(vals[:2])+[vals[2]]))
    return sorted(triples)

def smooth(v,primes):
    for p in primes:
        while v%p==0:v//=p
    return v==1

def graph(primes,hs,shift):
    # h=x+t, twice t is the shift; anchor sums are shift+1
    hs=[h for h in hs if h*2>=shift]
    vertices=sorted(set([shift/2,shift/2+1]+[h-shift/2 for h in hs]))
    corr=[0]*len(vertices)
    # Denominator factors of all x divide S (2 included).
    for j,(x,y) in enumerate((w.numerator,w.denominator) for w in vertices):
        for i in range(j):
            a,b=vertices[i].numerator,vertices[i].denominator
            if smooth(x*b+y*a,primes):
                corr[j]|=1<<i;corr[i]|=1<<j
    return vertices,corr

def cliques(vs,adj,sec):
    # Exact within sec when returned completed, heuristic lower bound otherwise.
    limit=monotonic()+sec; best=[];calls=0
    def expand(cur,mask):
        nonlocal best,calls
        calls+=1
        if calls%256==0 and monotonic()>limit:raise TimeoutError
        if len(cur)>len(best):best=cur[:]
        nodes=[]; colors=[];remaining=mask;c=0
        while remaining:
            c+=1;avail=remaining
            while avail:
                bit=avail&-avail;i=bit.bit_length()-1
                remaining^=bit;avail^=bit
                avail&=~adj[i];nodes.append(i);colors.append(c)
        for i,color in zip(reversed(nodes),reversed(colors)):
            if len(cur)+color<=len(best):return
            expand(cur+[i],mask&adj[i])
            mask^=1<<i
    try:
        expand([],(1<<len(vs))-1);done=True
    except TimeoutError:done=False
    return sorted(vs[i] for i in best),done,calls

def run(power,primes):
    B=10**power;tri=abc_triples(primes,B)
    hs=sorted({h for a,b,c in tri for h in (Fraction(a,b),Fraction(b,a))})
    print(json.dumps(dict(ABC=len(tri),candidates=len(hs),maxABC=max(z[-1] for z in tri),bound=str(B),S=primes)),flush=True)
    for shift in map(Fraction,[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]):
        if not smooth(shift.numerator+1,primes):continue
        vs,adj=graph(primes,hs,shift)
        arr,done,calls=cliques(vs,adj,8)
        for a,b in combinations(arr,2):
            assert smooth((a+b).numerator,primes) and smooth((a+b).denominator,primes)
        height=max(((a+b)/Fraction(gcd(a.numerator*b.denominator,b.numerator*a.denominator),a.denominator*b.denominator)).numerator for a,b in combinations(arr,2))
        print(json.dumps(dict(shift=str(shift),N=len(vs),edges=sum(x.bit_count() for x in adj)//2,n=len(arr),finished=done,branches=calls,primitiveHeight=height,A=[str(z) for z in arr])),flush=True)
if __name__=='__main__':
    run(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))))
