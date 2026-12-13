"""Exact complete palettes over small split-prime pools and unit phases."""
from itertools import combinations, product
from collections import Counter, defaultdict
from math import isqrt
import json
from experiment import mul, norm, split, C

PRIMES=(17,29,37,41,53,61,73,89)
UNITS=((1,0),(0,1),(-1,0),(0,-1))

def setup(ps,alphabet):
    gs=[split(p) for p in ps]; b=len(ps)//2
    base=[]
    for j,g in enumerate(gs):
        w=(g[0],-g[1])
        for k,h in enumerate(gs):
            if k!=j: w=mul(w,h)
        base.append(w)
    words=[(a,c,int((c-a)%3==2)) for a in range(3) for c in range(3) if a!=c]
    by=[[],[]]
    for w in product(words,repeat=b):
        by[sum(x[2] for x in w)%2].append(tuple(C[alphabet][d] for a,c,_ in w for d in (a,c)))
    return base,by

def points(base,phase,words):
    ws=[mul(w,UNITS[t]) for w,t in zip(base,phase)]
    out=[]
    for word in words:
        z=[mul(w,d) for w,d in zip(ws,word)]
        out.append((sum(t[0] for t in z),sum(t[1] for t in z)))
    return out

def signature(u,v):
    d=tuple((a[0]-b[0],a[1]-b[1]) for a,b in zip(u,v))
    return (sum(map(norm,d)),tuple(mul(d[j],(d[k][0],-d[k][1])) for j in range(len(d)) for k in range(j)))

def full(A,B):
    return {norm((x-u,y-v)) for x,y in A for u,v in B}

def inspect(A,B,by):
    fibers=defaultdict(dict); formal=set(); mergers=[]; pinExtra=0
    for i,a in enumerate(A):
        local=defaultdict(set)
        for j,c in enumerate(B):
            d=norm((a[0]-c[0],a[1]-c[1])); sig=signature(by[0][i],by[1][j]); formal.add(sig); local[d].add(sig)
            if sig not in fibers[d]: fibers[d][sig]=(i,j)
        pinExtra+=sum(len(S)-1 for S in local.values())
    for d,ss in fibers.items():
        if len(ss)>1: mergers.append([str(d),list(ss.values())])
    return {'formal':len(formal),'actual':len(fibers),'extra_at_A_pins':pinExtra,'mergers':mergers[:12]}

def run():
    reports=[]
    for alphabet in C:
        b=2; generic=78 if alphabet=='line' else 222
        hist=Counter(); examples=[]; count=0; edges=0; best=None
        for ps in combinations(PRIMES,4):
            base,by=setup(ps,alphabet)
            for tail in product(range(4),repeat=3):
                phase=(0,)+tail; A=points(base,phase,by[0]); B=points(base,phase,by[1]); n=len(A)
                assert len(set(A+B))==2*n
                K=len(full(A,B)); hist[K]+=1; count+=1; edges+=n*n
                assert K<=generic
                if K<generic and (best is None or K<best):
                    best=K; examples.append({'primes':ps,'phases':phase,'K':K,'witness':inspect(A,B,by)})
        reports.append({'alphabet':alphabet,'b':b,'generic':generic,'cases':count,'edges':edges,'histogram':sorted(hist.items()),'improving_records':examples})
    for alphabet in C:
        b=3; generic=1736 if alphabet=='line' else 7028
        hist=Counter(); examples=[]; count=0; edges=0; best=None
        # Deliberately unpadded, smallest six available split primes.
        ps=PRIMES[:6]; base,by=setup(ps,alphabet)
        for tail in product(range(4),repeat=5):
            phase=(0,)+tail; A=points(base,phase,by[0]); B=points(base,phase,by[1]); n=len(A)
            assert len(set(A+B))==2*n
            K=len(full(A,B)); hist[K]+=1; count+=1; edges+=n*n
            assert K<=generic
            if K<generic and (best is None or K<best):
                best=K; examples.append({'primes':ps,'phases':phase,'K':K,'witness':inspect(A,B,by)})
        reports.append({'alphabet':alphabet,'b':b,'generic':generic,'cases':count,'edges':edges,'histogram':sorted(hist.items()),'improving_records':examples})
    return reports
if __name__=='__main__': print(json.dumps(run(),separators=(',',':')))
