"""Build a finite mod-5 row assignment using degree-ordered paired switches."""
from collections import Counter
import hashlib
import json
import math
from pathlib import Path
import random
import sys

def sieve(n):
    a=bytearray([1])*(n+1); a[:2]=bytes(2)
    for k in range(2,math.isqrt(n)+1):
        if a[k]:a[k*k::k]=bytes((n-k*k)//k+1)
    return a

def solve(x, N, table, rounds=12):
    y=5*N+2
    allowed=[p for p in range(2,x+1) if table[p] and p%5 in (2,3)]
    payers=[p for p in allowed if 11*p>y and 5*p<x and p>y//19]
    qset=[q for q in allowed if q%5==2 and 5*q>x]
    # For q and r in these ranges, the only private signed targets are q and r.
    lists={}
    for p in payers:
        rows=[]
        for q in qset:
            if q>=10*p:break
            r=10*p-q
            if r<=x and 5*r>x and table[r] and r%5==3:
                rows.append((q,r))
        if rows:lists[p]=rows
    degree=Counter(q for edges in lists.values() for edge in edges for q in edge)
    rng=random.Random(391)
    best=[]
    for rnd in range(rounds):
        ps=list(lists)
        rng.shuffle(ps)
        # Small-pool payers have first choice of scarce recipients.
        ps.sort(key=lambda p:(len(lists[p])//(1+rnd%5),rng.random()))
        used=set()
        matches=[]
        for p in ps:
            edges=[e for e in lists[p] if e[0] not in used and e[1] not in used]
            if not edges: continue
            q,r=min(edges,key=lambda e:degree[e[0]]+degree[e[1]]+rng.randrange(1+5*rnd))
            matches.append((p,q,r));used.update((p,q,r))
        if len(matches)>len(best):best=matches
        if len(best)==len(lists):break
    def site(p):
        signed=p if p%5==2 else -p
        return N+(signed-2)//5
    exterior=[p for p in range(x+1,y+1) if table[p] and p%5 in (2,3) and 0<=site(p)<=2*N]
    if len(best)<len(exterior):
        return None, (len(exterior),len(best),len(lists))
    matched=[[*primes,h] for primes,h in zip(best,exterior)]
    rows={p:(N-2*pow(5,-1,p))%p for p in allowed}
    for p,q,r,extra in matched:
        assert abs(site(q)-site(r))==2*p
        rows[p]=site(q)%p;rows[q]=site(p)%q;rows[r]=site(extra)%r
    hits=bytearray(2*N+1)
    for p,a in rows.items():hits[a::p]=bytes([1])*len(hits[a::p])
    if hits.count(0):return None,('holes',hits.count(0))
    out={'cutoff':x,'center':N,'sites':2*N+1,'moves':matched,
         'eligible_payers':len(lists),'matching_size':len(best),'edges':sum(map(len,lists.values())),
         'rows':len(rows),'rows_sha256':hashlib.sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest()}
    return out,(len(exterior),len(best),len(lists))

if __name__=='__main__':
    x=int(sys.argv[1])
    table=sieve(2*x)
    low=x//5
    high=23*x//100
    best=None
    while low<=high:
        mid=(low+high)//2
        cert,stats=solve(x,mid,table)
        print(mid,2*mid+1,stats,flush=True)
        if cert:
            best=cert;low=mid+1
        else:high=mid-1
    if best:
        Path(sys.argv[2]).write_text(json.dumps(best,separators=(',',':'))+'\n')
        print('CERTIFIED',best['sites'],best['rows_sha256'],flush=True)
