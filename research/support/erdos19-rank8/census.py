#!/usr/bin/env python3
"""Independent rank-eight support-12 census for E19. Incidence-class extension
follows W9061632's six/seven census; uses a new critical graph classification."""
from itertools import combinations, permutations, product
import json, pathlib, time
HERE=pathlib.Path(__file__).resolve().parent

def incidence(F):
    return tuple(sum(1<<i for i,b in enumerate(F) if b>>v&1) for v in range(max(F,default=0).bit_length()))

def extend(F, required=None, maxsize=5, minsize=3):
    sig=incidence(F); n=len(sig); reps={}
    for v,s in enumerate(sig): reps.setdefault(s,v)
    cost=sum(b.bit_count()*(b.bit_count()-1)//2-1 for b in F)
    for k in range(minsize,maxsize+1):
        if cost+k*(k-1)//2-1>23: continue
        for j in range(max(0,k+n-12),min(k,len(reps))+1):
            for ss in combinations(reps,j):
                u=0; b=((1<<(k-j))-1)<<n
                for s in ss:
                    if u&s: break
                    u|=s; b|=1<<reps[s]
                else:
                    if required is None or required==u: yield F+(b,)

def canon(F):
    S=incidence(F); m=len(F); n=len(S)
    a=[x.bit_count() for x in F]; b=[x.bit_count() for x in S]
    while True:
        ka=[(a[i],tuple(sorted(b[j] for j in range(n) if F[i]>>j&1))) for i in range(m)]
        ra={x:i for i,x in enumerate(sorted(set(ka)))}; aa=[ra[x] for x in ka]
        kb=[(b[j],tuple(sorted(aa[i] for i in range(m) if S[j]>>i&1))) for j in range(n)]
        rb={x:i for i,x in enumerate(sorted(set(kb)))}; bb=[rb[x] for x in kb]
        if len(set(a))==len(set(aa)) and len(set(b))==len(set(bb)): a=aa; break
        a,b=aa,bb
    groups=[[i for i in range(m) if a[i]==x] for x in sorted(set(a))]
    best=None
    for orders in product(*(permutations(g) for g in groups)):
        order=sum(orders,())
        p=tuple(sorted(sum(1<<j for j,i in enumerate(order) if s>>i&1) for s in S))
        if best is None or p<best: best=p
    return tuple(sum(1<<v for v,s in enumerate(best) if s>>i&1) for i in range(m))

def complete(F):
    return sorted(set(F)|{(1<<i)|(1<<j) for i,j in combinations(range(13),2) if all((b&(1<<i|1<<j))!=(1<<i|1<<j) for b in F)})

def coloring(F,k):
    n=len(F); adj=[sum(1<<j for j,b in enumerate(F) if j!=i and b&F[i]) for i in range(n)]
    c=[-1]*n; forbidden=[0]*n; cnt=[[0]*k for _ in range(n)]
    def rec(todo, used):
        if not todo:return True
        ids=[i for i in range(n) if todo>>i&1]
        i=max(ids,key=lambda i:(forbidden[i].bit_count(),(adj[i]&todo).bit_count(),adj[i].bit_count()))
        options=((1<<min(k,used+1))-1)&~forbidden[i]
        while options:
            bit=options&-options; options-=bit; co=bit.bit_length()-1;c[i]=co
            neigh=adj[i]&todo
            while neigh:
                z=neigh&-neigh; neigh-=z;j=z.bit_length()-1;cnt[j][co]+=1;forbidden[j]|=bit
            if rec(todo^(1<<i),max(used,co+1)):return True
            neigh=adj[i]&todo
            while neigh:
                z=neigh&-neigh; neigh-=z;j=z.bit_length()-1;cnt[j][co]-=1
                if not cnt[j][co]:forbidden[j]&=~bit
            c[i]=-1
        return False
    return c if rec((1<<n)-1,0) else None

def main():
    start=time.time(); layer=[()]
    for i in range(6):
        layer=[ch for f in layer for ch in extend(f,(1<<i)-1,maxsize=f[-1].bit_count() if f else 5)]
        print('K6 stage',i+1,len(layer),flush=True)
    terms=set(); count=0
    for f in layer:
        for g in extend(f):
            for h in extend(g,maxsize=g[-1].bit_count()):
                if len(incidence(h))==12:
                    count+=1; terms.add(canon(h))
    print('K6',count,len(terms),time.time()-start,flush=True)
    clique=set(terms)
    layer=[()]
    for i in range(8):
        req=sum(1<<j for j in range(i) if not (i<5 and j<5 and (i-j)%5 in (1,4)))
        layer=[ch for f in layer for ch in extend(f,req)]
        dd={tuple(sorted(incidence(f))):f for f in layer};layer=list(dd.values())
        print('C5 complement stage',i+1,len(layer),flush=True)
    odd={canon(f) for f in layer if len(incidence(f))==12}
    print('C5',len(odd),len(clique&odd),time.time()-start,flush=True)
    terms|=odd
    rows=[]
    for idx,f in enumerate(sorted(terms)):
        assert len(incidence(f))==12 and len(f)==8
        assert all((a&b).bit_count()<=1 for a,b in combinations(f,2))
        assert coloring(f,5) is None
        full=complete(f); assert len(full)>=55
        cs=coloring(full,13)
        if cs is None: raise Exception(f)
        assert all(c!=d or not (a&b) for (a,c),(b,d) in combinations(zip(full,cs),2))
        rows.append({'large':f,'all':full,'colors':cs})
        if idx%100==0: print('colored',idx,'/',len(terms),time.time()-start,flush=True)
    result={'rank':8,'K6_classes':len(clique),'C5_join_K3_classes':len(odd),'intersection':len(clique&odd),'cases':rows}
    (HERE/'rank8-certificates.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
    print('complete',len(rows),time.time()-start,flush=True)
if __name__=='__main__': main()
