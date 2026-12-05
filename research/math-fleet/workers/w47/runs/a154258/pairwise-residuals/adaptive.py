"""Search a finite conditional certificate for simultaneous pairwise coprimality of residuals."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from random import Random
import json, time
from find import catalogue,indices

@lru_cache(None)
def factors(d):
    out=[];p=2
    while p*p<=d:
        if d%p==0:
            out.append(p)
            while d%p==0:d//=p
        p+=1
    if d>1:out.append(d)
    return tuple(p for p in out if p!=2)

def solve(k,limit,max_depth,max_cost,work_seconds,output):
    begin=time.monotonic()
    raw=catalogue(limit); roots=[];tables=[]
    for parity in (0,1):
        xs=sorted(x for x in raw if (1+x)%2==parity)
        pairs={(i,j):[(p,xs[i]%p) for p in factors(xs[j]-xs[i])] for i,j in combinations(range(len(xs)),2)}
        conditions=sorted({q for cs in pairs.values() for q in cs})
        key={q:i for i,q in enumerate(conditions)}
        byprime={}
        for (p,r),i in key.items():byprime[p]=byprime.get(p,0)|(1<<i)
        weights=[[0]*len(xs) for _ in xs]
        for (i,j),cs in pairs.items():
            weights[i][j]=weights[j][i]=sum(1<<key[c] for c in cs)
        table=[];cache={}
        def branch(pos,irrelevant,depth):
            if time.monotonic()-begin>work_seconds:raise TimeoutError('time budget reached')
            if pos in cache:return cache[pos]
            todo=((1<<len(conditions))-1)&~(pos|irrelevant)
            g=[sum(1<<j for j in range(len(xs)) if i!=j and not (weights[i][j]&pos)) for i in range(len(xs))]
            def pick(chosen,avail,used,budget):
                if len(chosen)==k:return chosen,used
                need=k-len(chosen)
                if avail.bit_count()<need:return None
                options=[]
                for i in indices(avail):
                    ex=used
                    for j in chosen:ex|=weights[i][j]&todo
                    cnt=ex.bit_count()
                    if cnt<=budget:options.append((cnt,-(g[i]&avail).bit_count(),i,ex))
                if len(options)<need:return None
                for _,_,i,ex in sorted(options):
                    avail &=~(1<<i)
                    got=pick(chosen+[i],avail&g[i],ex,budget)
                    if got is not None:return got
                return None
            for budget in range(max_cost+1 if depth else 1):
                choice=pick([],(1<<len(xs))-1,0,budget)
                if choice is not None:break
            else:return None
            members,bits=choice
            children=[]
            for i in indices(bits):
                p,r=conditions[i];bit=1<<i
                child=branch(pos|bit,irrelevant|(byprime[p]^bit),depth-1)
                if child is None:return None
                children.append((p,r,child))
            idx=len(table);table.append(dict(shifts=sorted(xs[i] for i in members),exceptions=children))
            cache[pos]=idx
            return idx
        top=branch(0,0,max_depth)
        if top is None:print('failed',parity,len(table),flush=True);return
        print('parity',parity,'nodes',len(table),flush=True)
        roots.append(top);tables.append(table)
    shifts=sorted({x for table in tables for row in table for x in row['shifts']})
    output.write_text(json.dumps(dict(k=k,root=roots,nodes=tables,shifts={str(x):raw[x] for x in shifts}),separators=(',',':'))+'\n')
    print('maximum',max(shifts),'nodes',sum(map(len,tables)),flush=True)

if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('k',type=int);p.add_argument('limit',type=int);p.add_argument('output',type=Path)
    p.add_argument('--depth',type=int,default=12);p.add_argument('--cost',type=int,default=4)
    p.add_argument('--seconds',type=int,default=120)
    a=p.parse_args();solve(a.k,a.limit,a.depth,a.cost,a.seconds,a.output)
