#!/usr/bin/env python3
"""Independent clique-partition enumeration of the critical incidence cores."""
from itertools import combinations, product
from collections import Counter
from census import canon, incidence, complete, coloring
import pathlib,json,time
HERE=pathlib.Path(__file__).resolve().parent

def cores(m,edges):
    # Each multiply incident point contributes one clique of the intersection graph.
    es=tuple(sorted(edges)); pos={e:i for i,e in enumerate(es)}
    full=(1<<len(es))-1; cliques=[]; byedge=[[] for _ in es]
    for s in range(2,m+1):
        for v in combinations(range(m),s):
            pairs=list(combinations(v,2))
            if all(e in pos for e in pairs):
                mask=sum(1<<pos[e] for e in pairs)
                idx=len(cliques); cliques.append((v,mask))
                for e in pairs:byedge[pos[e]].append(idx)
    rows=[]; deg=[0]*m
    def dfs(left):
        if not left:
            # Choose private singleton counts to reach line sizes 3,4,5, subject to budget.
            opts=[range(max(3,d),6) for d in deg]
            for sizes in product(*opts):
                if sum(k*(k-1)//2-1 for k in sizes)>23:continue
                n=len(rows)+sum(k-d for k,d in zip(sizes,deg))
                if n>12:continue
                masks=[sum(1<<i for i,v in enumerate(rows) if j in v) for j in range(m)]
                t=len(rows)
                for j,k in enumerate(sizes):
                    for _ in range(k-deg[j]):masks[j]|=1<<t;t+=1
                yield tuple(masks)
            return
        i=(left&-left).bit_length()-1
        for idx in byedge[i]:
            v,mask=cliques[idx]
            if mask&left!=mask or any(deg[j]==5 for j in v):continue
            for j in v:deg[j]+=1
            rows.append(v)
            yield from dfs(left^mask)
            rows.pop()
            for j in v:deg[j]-=1
    yield from dfs(full)

def extensions(F):
    # Enumerate actual subsets of the fixed 12 points, not incidence classes.
    n=len(incidence(F)); spent=sum(k*(k-1)//2-1 for k in (b.bit_count() for b in F))
    for k in range(3,6):
        if spent+k*(k-1)//2-1>23:continue
        for j in range(max(0,k+n-12),min(k,n)+1):
            for vv in combinations(range(n),j):
                mask=sum(1<<v for v in vv)|(((1<<(k-j))-1)<<n)
                if all((mask&b).bit_count()<=1 for b in F):yield F+(mask,)

def main():
    start=time.time()
    K6=set(combinations(range(6),2))
    c6={canon(f) for f in cores(6,K6)}
    print('K6 independent core classes',len(c6),flush=True)
    c7={canon(g) for f in c6 for g in extensions(f)}
    print('K6 independent 7-extension classes',len(c7),flush=True)
    raw=set()
    for f in c7:
        for g in extensions(f):
            if len(incidence(g))==12:raw.add(canon(g))
    print('K6 independent rank8',len(raw),flush=True)
    e8=set(combinations(range(8),2))-{tuple(sorted((i,(i+1)%5))) for i in range(5)}
    c8={canon(f) for f in cores(8,e8)}
    print('C5 complement independent <=12 support',len(c8),'support distribution',dict(Counter(map(lambda f:len(incidence(f)),c8))),flush=True)
    raw|={f for f in c8 if len(incidence(f))==12}
    result=json.loads((HERE/'rank8-certificates.json').read_text())
    assert raw=={tuple(r['large']) for r in result['cases']}
    assert all(coloring(f,5) is None for f in raw)
    print('Independent clique partitions and unrestricted actual-point extensions agree',len(raw),time.time()-start,flush=True)
if __name__=='__main__':main()
