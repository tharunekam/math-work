from itertools import product,combinations
from collections import Counter
F=range(3)
def add(a,b):return tuple((x+y)%3 for x,y in zip(a,b))
def neg(a):return tuple(-x%3 for x in a)
def T(a):return tuple((a[i]+(a[i+1] if i<6 else 0))%3 for i in range(7))
def norm(a):
    c=next(x for x in a if x)
    return a if c==1 else neg(a)
def orbits(xs,f):
    xs=set(xs); res=[]
    while xs:
        a=min(xs); o=[a]; b=f(a)
        while b!=a:
            o.append(b); b=f(b)
        assert set(o)<=xs
        xs.difference_update(o);res.append(tuple(o))
    return res
P=orbits([(x+(0,)*4) for x in product(F,repeat=3) if any(x) and x==norm(x)],lambda a:norm(T(a)))
A=orbits([x+(1,) for x in product(F,repeat=6)],T)
assert len(A)==81 and all(len(a)==9 for a in A)
fixed=next(o[0] for o in P if len(o)==1)
caps=[]
for o in P:
    if len(o)!=3:continue
    C=(fixed,)+o
    if all(norm(add(a,b)) not in C and norm(add(a,neg(b))) not in C for a,b in combinations(C,2)):
        caps.append(C)
print('caps',len(caps))
for C in caps:
    O={x:i for i,o in enumerate(A) for x in o}
    forbidden=set(); triples=set(); pairs=set()
    for x,y in combinations(O,2):
        i,j=O[x],O[y]
        z=neg(add(x,y));k=O[z]
        edge=tuple(sorted({i,j,k}))
        if len(edge)==1:forbidden.update(edge)
        elif len(edge)==2:pairs.add(edge)
        else:triples.add(edge)
        if norm(add(x,neg(y))) in C:
            if i==j:forbidden.add(i)
            else:pairs.add(tuple(sorted((i,j))))
    allowed=set(range(81))-forbidden
    pairs={e for e in pairs if set(e)<=allowed}
    triples={e for e in triples if set(e)<=allowed and not any(p in pairs for p in combinations(e,2))}
    print('allowed',len(allowed),'pairs',len(pairs),'triples',len(triples),flush=True)
    # exact DFS seek independent set of 12. A chosen vertex turns every incident triple into a new pair.
    pm=[0]*81;tm=[[] for _ in range(81)]
    for i,j in pairs:pm[i]|=1<<j;pm[j]|=1<<i
    for i,j,k in triples:
        tm[i].append((j,k));tm[j].append((i,k));tm[k].append((i,j))
    def bits(b):
        while b:
            l=b&-b;yield l.bit_length()-1;b-=l
    # candidate upper bound by greedily partitioning into conflict cliques; only one per clique
    def colorbound(mask,pm,limit):
        n=0
        while mask:
            n+=1
            if n>=limit:return True
            cand=mask
            while cand:
                i=max(bits(cand),key=lambda i:(pm[i]&cand).bit_count())
                bit=1<<i;mask^=bit;cand&=pm[i]&mask
        return False
    visits=[0]
    def dfs(mask,pm,chosen):
        visits[0]+=1
        need=12-len(chosen)
        if need==0:return chosen
        if mask.bit_count()<need:return None
        if not colorbound(mask,pm,need):return None
        i=max(bits(mask),key=lambda j:(pm[j]&mask).bit_count())
        rest=mask^(1<<i)
        take=rest&~pm[i]
        pn=pm.copy()
        for j,k in tm[i]:
            if (take>>j)&1 and (take>>k)&1:
                pn[j]|=1<<k;pn[k]|=1<<j
        got=dfs(take,pn,chosen+(i,))
        if got is not None:return got
        return dfs(rest,pm,chosen)
    got=dfs(sum(1<<i for i in allowed),pm,())
    print('result',got,'nodes',visits[0],flush=True)
