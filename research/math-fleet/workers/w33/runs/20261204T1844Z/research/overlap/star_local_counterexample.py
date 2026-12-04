"""Targeted search against the unproved local-optimality => D<=0 route.

Only a discovered explicit graph, independently checked below, is evidence.
No unsuccessful search is interpreted as a theorem.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter
import json, random, time

ROOT = Path(__file__).resolve().parent

def independent_best(conflict, weights):
    best = (-1, -1, 0)
    n = len(conflict)
    def rec(left, take, size, weight):
        nonlocal best
        if size + left.bit_count() < best[0]:
            return
        if not left:
            if (size, weight) > best[:2]:
                best = size, weight, take
            return
        bit = left & -left
        i = bit.bit_length()-1
        rest = left ^ bit
        rec(rest & ~conflict[i], take | bit, size+1, weight+weights[i])
        rec(rest, take, size, weight)
    rec((1 << n)-1, 0, 0, 0)
    return best

def run(n, seed):
    rng = random.Random(seed)
    N = 1 << n
    stars = [0]*N
    edges = [(x,i) for x in range(N) for i in range(n) if not x & (1<<i)]
    rng.shuffle(edges)
    def set_edge(x,i,value):
        bit=1<<i
        y=x^bit
        if value:
            stars[x] |= bit
            stars[y] |= bit
        else:
            stars[x] &= ~bit
            stars[y] &= ~bit
    for x,i in edges:
        y=x^(1<<i)
        if all(not ((stars[x]>>j)&1 and (stars[y]>>j)&1 and (stars[x^(1<<j)]>>i)&1)
               for j in range(n) if j!=i):
            set_edge(x,i,True)
    sweeps = 0
    while True:
        changed = False
        order=list(range(N));rng.shuffle(order)
        for x in order:
            old=stars[x]
            conflict=[0]*n
            for i,j in combinations(range(n),2):
                if (stars[x^(1<<i)]>>j)&1 and (stars[x^(1<<j)]>>i)&1:
                    conflict[i] |= 1<<j
                    conflict[j] |= 1<<i
            weights=[2*(stars[x^(1<<i)].bit_count()-((old>>i)&1))+1 for i in range(n)]
            best=independent_best(conflict,weights)
            oldscore=(old.bit_count(),sum(weights[i] for i in range(n) if (old>>i)&1))
            if best[:2] > oldscore:
                for i in range(n):
                    if ((old^best[2])>>i)&1:
                        set_edge(x,i,bool((best[2]>>i)&1))
                changed=True
        sweeps += 1
        if not changed:
            break
    deg=[s.bit_count() for s in stars]
    m=sum(deg)//2
    sq=Counter()
    for i,j in combinations(range(n),2):
        for x in range(N):
            if x & ((1<<i)|(1<<j)):
                continue
            hits=[bool((stars[x]>>i)&1), bool((stars[x]>>j)&1),
                  bool((stars[x^(1<<i)]>>j)&1), bool((stars[x^(1<<j)]>>i)&1)]
            assert sum(hits)<4
            if hits in ([True,False,False,True],[False,True,True,False]):
                sq['opposite_two']+=1
            else:
                sq[str(sum(hits))]+=1
    D=sq['0']-sq['opposite_two']
    assert sum(d*d for d in deg)==2*n*m-2*sum(sq.values())+2*D
    summary={'n':n,'seed':seed,'edges':m,'density':m/(n*N/2),'D':D,
             'degrees':dict(Counter(deg)),'squares':dict(sq),'sweeps':sweeps}
    return summary,stars

if __name__=='__main__':
    start=time.monotonic()
    records=[]
    found=None
    for n in [5,6,7,8]:
        for seed in range(30):
            rec,stars=run(n,seed)
            records.append(rec)
            if rec['D']>0 and rec['density']>0.5:
                found={'summary':rec,'edges':[[x,x^(1<<i)] for x,s in enumerate(stars)
                    for i in range(n) if not x&(1<<i) and (s>>i)&1]}
                (ROOT/'star-local-positive-D.json').write_text(json.dumps(found,indent=2)+'\n')
                print('FOUND',rec,flush=True)
                break
        if found:
            break
        print('dimension',n,'best',max(r['edges'] for r in records if r['n']==n),flush=True)
    (ROOT/'star-local-search-receipt.json').write_text(json.dumps({'seconds':time.monotonic()-start,'records':records},indent=2)+'\n')
    print('seconds',time.monotonic()-start,flush=True)
