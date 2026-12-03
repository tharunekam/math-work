"""One bounded numerical relaxation for q-multinomial candidates.

Every graph uses the distinct ordinary multinomial values for all partitions
of 1 <= N <= D. All graph edges and the final witness support are exact.
The deterministic clique search reports completeness only after exhausting
all branches of its coloring-bound search.
"""
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations
from math import factorial, gcd, log, prod
from time import monotonic
import json
import random

ORDERS = (12, 16, 20, 24)
PRIMES = tuple(i for i in range(2, 2 * max(ORDERS) + 1)
               if all(i % p for p in range(2, int(i**0.5)+1)))
BUDGET = 25000

def partitions(n, bound):
    if n == 0:
        yield ()
    for part in range(min(n,bound), 0, -1):
        for rest in partitions(n-part, part):
            yield (part,)+rest

def catalogue():
    entries={}; counts={}; cumulative=0
    for n in range(1,max(ORDERS)+1):
        for part in partitions(n,n):
            cumulative+=1
            v=factorial(n)//prod(factorial(i) for i in part)
            if v not in entries:entries[v]=(n,part)
        if n in ORDERS:counts[n]=cumulative
    return entries,counts

def bits(mask):
    while mask:
        bit=mask&-mask
        yield bit.bit_length()-1
        mask-=bit

def clique_search(adj):
    n=len(adj)
    perm=sorted(range(n),key=lambda i:(-adj[i].bit_count(),i))
    loc={v:i for i,v in enumerate(perm)}
    a=[sum(1<<loc[j] for j in bits(adj[i])) for i in perm]
    best=[];states=0;rr=random.Random(126)
    seeds=list(range(min(n,72)))+rr.sample(range(n),min(64,n))
    for seed in seeds:
        partial=[seed];open_set=a[seed]
        while open_set:
            v=max(bits(open_set),key=lambda i:(a[i]&open_set).bit_count())
            partial.append(v);open_set &= a[v]
        if len(partial)>len(best):best=partial
    greedy_size=len(best)
    def color(mask):
        ordered=[];bounds=[];level=0
        while mask:
            level+=1;avail=mask
            while avail:
                bit=avail&-avail;v=bit.bit_length()-1
                ordered.append(v);bounds.append(level)
                mask^=bit;avail=(avail^bit)&~a[v]
        return ordered,bounds
    def expand(prefix,mask):
        nonlocal states,best
        states+=1
        if states>BUDGET:raise StopIteration
        nodes,colors=color(mask)
        for v,bound in zip(reversed(nodes),reversed(colors)):
            if len(prefix)+bound<=len(best):return
            ext=prefix+[v];candidates=mask&a[v]
            if not candidates:
                if len(ext)>len(best):best=ext
            elif len(ext)+candidates.bit_count()>len(best):
                expand(ext,candidates)
            mask^=1<<v
    complete=True
    try:expand([], (1<<n)-1)
    except StopIteration:complete=False
    return sorted(perm[i] for i in best),complete,states,greedy_size

@lru_cache(maxsize=65536)
def required_prime(x):
    # Input is a positive raw pair sum. Return largest prime factor if it is
    # <= 48; otherwise the sentinel is greater than every requested y.
    highest=1
    for p in PRIMES:
        if x%p:continue
        highest=p
        while x%p==0:x//=p
        if x==1:return highest
    return 2*max(ORDERS)+1 if x!=1 else highest

def witness_support(values,y):
    support=set()
    for u,v in combinations(values,2):
        z=u+v
        for p in PRIMES:
            if p>y:break
            if z%p==0:
                support.add(p)
                while z%p==0:z//=p
        assert z==1,(u,v,y,z)
    return sorted(support)

def main():
    entries,counts=catalogue()
    values=sorted(entries, key=lambda v:(entries[v][0],v))
    lim={d:sum(t[0]<=d for t in entries.values()) for d in ORDERS}
    processed=0
    # Compute once per new vertex, retain only one byte per possible edge.
    rows=[]
    for d in ORDERS:
        for i in range(processed,lim[d]):
            u=values[i];rows.append(bytes(required_prime(u+v) for v in values[:i]))
        processed=lim[d];sub=values[:processed]
        for y in (d,2*d):
            a=[0]*processed;edge_count=0
            for i,row in enumerate(rows):
                bit=1<<i;lower=0
                for j,p in enumerate(row):
                    if p<=y:
                        a[j]|=bit;lower|=1<<j;edge_count+=1
                a[i]|=lower
            witness,complete,states,greedy_size=clique_search(a)
            assert all(a[i]>>j&1 for i,j in combinations(witness,2))
            selected=sorted(sub[i] for i in witness);g=reduce(gcd,selected)
            primes=witness_support(selected,y)
            reduced=[v//g for v in selected]
            reduced_primes=witness_support(reduced,y)
            h=lambda part:(sum(part)**2-sum(i*i for i in part))//2
            def record(v):
                order,part=entries[v];ones=part.count(1)
                return dict(value=str(v),order=order,partition=list(part),degreeAtLabel=h(part))
            n=len(witness)
            report=dict(D=d,y=y,partitionsExamined=counts[d],distinctValues=processed,
                pairsTested=processed*(processed-1)//2,edges=edge_count,
                cliqueSize=n,maximumProved=complete,greedySize=greedy_size,
                searchStates=states,nodeBudget=BUDGET,cliqueOverY=str(Fraction(n,y)),
                primesAtMostY=sum(p<=y for p in PRIMES),pairSumPrimeSupport=primes,
                actualSupportTimesLogNOverN=len(primes)*log(n)/n,
                commonGCD=str(g),gcdReducedValues=[str(v) for v in reduced],
                gcdReducedPairSumPrimeSupport=reduced_primes,
                largestPrimitivePairSum=str(max((u+v)//gcd(u,v) for u,v in combinations(selected,2))),
                witness=[record(v) for v in selected])
            print(json.dumps(report,separators=(',',':')),flush=True)
if __name__=='__main__':main()
