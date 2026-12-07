"""Independent exact tail replay for the four-row reconfiguration component."""
from collections import Counter,deque
from itertools import product
from pathlib import Path
import json,sys


def poly(rows,H,omit=None):
    a=[1]+[0]*H
    for j,s in enumerate(rows):
        if j==omit:continue
        old=a[:]
        for i,c in enumerate(s,1):
            d=(j+1)*i
            if d>H:break
            sign=1 if c=='+' else -1
            for k in range(d,H+1):a[k]+=sign*old[k-d]
    return a


def tails(raw,H=136):
    f=len(raw[0]);s=list(raw);m=H-f
    if 2*(f+1)<=H:raise ValueError("tail is nonlinear")
    a=poly(raw,H)[f+1:]
    Q=[poly(raw,m-1,j) for j in range(9)]
    D=[[j for j in range(9) if (f+i+1)%(j+1)==0] for i in range(m)]
    bounds=[[sum(abs(Q[j][i-k]) for k in range(l,i+1) for j in D[k]) for i in range(m)] for l in range(m)]
    def rec(i):
        if i==m:
            yield tuple(s);return
        if any(abs(a[k])>1+bounds[i][k] for k in range(i,m)):return
        for sig in product((-1,1),repeat=len(D[i])):
            if abs(a[i]+sum(sig))>1:continue
            for j,z in zip(D[i],sig):
                s[j]+='+' if z>0 else '-'
                for k in range(i,m):a[k]+=z*Q[j][k-i]
            yield from rec(i+1)
            for j,z in zip(D[i],sig):
                s[j]=s[j][:-1]
                for k in range(i,m):a[k]-=z*Q[j][k-i]
    yield from rec(0)


if __name__=='__main__':
    here=Path(__file__).resolve().parent
    source=Path(sys.argv[1])
    words={tuple(l.split()[1:]) for l in source.read_text().splitlines()}
    donor=(here/'donor-5.txt').read_text().split()
    f=len(next(iter(words))[0]);baseline=tuple(s[:f//j] for j,s in enumerate(donor,1))
    assert baseline in words
    # All the enumerated rows coincide through 68; the unsigned high residuals
    # are therefore affine functions of their changed signs.
    common=min((i*j for word in words for j,(s,t) in enumerate(zip(word,baseline),1)
                for i,(a,b) in enumerate(zip(s,t),1) if a!=b),default=f+1)-1
    seeds=sorted(words);alltails=[];survivors=0
    for word in seeds:
        vv=list(tails(word))
        if vv:survivors+=1
        alltails.extend(vv)
        if word!=baseline and vv:print("ESCAPE",word,vv[0],flush=True)
    S=set(alltails);start=tuple(s[:136//j] for j,s in enumerate(donor,1))
    dist={start:0};todo=deque([start])
    while todo:
        a=todo.popleft()
        for b in S:
            if b not in dist and sum(x!=y for x,y in zip(a,b))<=4:
                dist[b]=dist[a]+1;todo.append(b)
    endpoints=Counter()
    for w in dist:
        for c in '+-':
            r=(w[0]+c,)+w[1:];co=poly(r,137)
            assert max(map(abs,co[:137]))==1
            endpoints[co[137]]+=1
    print(json.dumps(dict(cut=f,prefixes=len(seeds),common=common,extendible=survivors,
                          flat136=len(S),component=len(dist),
                          distances=sorted(Counter(dist.values()).items()),
                          endpoint=sorted(endpoints.items())),sort_keys=True))
