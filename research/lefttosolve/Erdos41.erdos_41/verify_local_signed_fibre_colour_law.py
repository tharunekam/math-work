"""Exact finite checks of the overlap and conditional colour assertions."""
from itertools import combinations_with_replacement, product
from collections import Counter, defaultdict
from random import Random
from math import comb
rng=Random(41)

def b3(a):
    sums=[sum(x) for x in combinations_with_replacement(a,3)]
    return len(set(sums))==len(sums)

def greedy(n):
    a=[0]
    while len(a)<n:
        x=a[-1]+1+rng.randrange(15)
        while not b3(a+[x]): x+=1
        a.append(x)
    return a

def records(a,p):
    out={}
    for P in combinations_with_replacement(a,p):
        for N in combinations_with_replacement(a,3-p):
            if set(P)&set(N): continue
            v=sum(P)-sum(N)
            assert v not in out
            out[v]=(P,N)
    return out

def sites(r): return r[0]+r[1]

def mark(r,c): return tuple(c[x] for x in sites(r))

pairs=diff_cells=tests=good_positions=bad_positions=colour_assignments=0
rows=[[0,1,4,16], [0,4,5,23,44,55,169,267,462,614,824,1056,1347,1719,2074]]
rows += [greedy(rng.randint(3,10)) for _ in range(30)]
for a in rows:
    assert b3(a)
    n=len(a); layers=[records(a,p) for p in range(4)]
    for p,R in enumerate(layers):
        assert sum(len(set(sites(r)))<3 for r in R.values())<=3*n*n
        for q,S in enumerate(layers):
            hist=Counter()
            # Only shared-site pairs are needed; index by shared site, deduplicate.
            idx=defaultdict(set)
            for y,s in S.items():
                for x in set(sites(s)): idx[x].add(y)
            for x,r in R.items():
                js=set().union(*(idx[z] for z in set(sites(r))))
                for y in js:
                    if r==S[y]: continue
                    hist[x-y]+=1; pairs+=1
            assert max(hist.values(),default=0)<=72*n*n
            diff_cells+=len(hist)
    for _ in range(30):
        k=rng.randrange(1,9)
        slots=[]
        for j in range(k):
            p=rng.randrange(4)
            # Random rank restrictions and overlapping subfamilies.
            lo=rng.randrange(n); hi=rng.randrange(lo,n)
            allowed=set(a[lo:hi+1])
            L={x:r for x,r in layers[p].items() if set(sites(r))<=allowed}
            h=rng.randint(-max(a)-1,max(a)+1)
            if slots and rng.random()<.15: L,h=slots[-1]
            slots.append((L,h))
        bases=set().union(*({v-h for v in L} for L,h in slots))
        bad=0
        for t in bases:
            vec=[L.get(t+h) for L,h in slots]
            distinct=set(r for r in vec if r is not None)
            used=[x for r in distinct for x in sites(r)]
            if len(used)!=len(set(used)):
                bad+=1; bad_positions+=1
                continue
            good_positions+=1
            # Every assignment of used sites gives the reference independent word.
            if len(used)<=9 and rng.random()<.07:
                actual=Counter()
                for bits in product(range(2),repeat=len(used)):
                    c=dict(zip(used,bits))
                    actual[tuple(None if r is None else mark(r,c) for r in vec)]+=1
                    colour_assignments+=1
                assert len(actual)==2**len(used) and set(actual.values())=={1}
                # Independent triples assigned directly to distinct records.
                ref=set()
                rr=list(distinct)
                for bits in product(range(2),repeat=3*len(rr)):
                    c={r:bits[3*j:3*j+3] for j,r in enumerate(rr)}
                    ref.add(tuple(None if r is None else c[r] for r in vec))
                assert set(actual)==ref
        assert bad <= (3*k+72*comb(k,2))*n*n
        tests+=1
print(dict(rows=len(rows),shared_pairs=pairs,difference_cells=diff_cells,slot_tests=tests,good_positions=good_positions,bad_positions=bad_positions,colour_assignments=colour_assignments))
