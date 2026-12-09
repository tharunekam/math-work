from itertools import product, combinations
from collections import Counter
V=list(product(range(3),repeat=4)); Z=(0,)*4
index={x:i for i,x in enumerate(V)}
add=lambda a,b:tuple((x+y)%3 for x,y in zip(a,b))
neg=lambda a:tuple(-x%3 for x in a)
norm=lambda a:min(a,neg(a))
P=[x for x in V if x!=Z and norm(x)==x]
axes=[norm(tuple(int(i==j) for i in range(4))) for j in range(4)]
def extend(A,rest):
    if len(A)==10:
        yield A; return
    forbidden={norm(d) for x,y in combinations(A,2) for d in (add(x,y),add(x,neg(y)))}
    rest=[x for x in rest if x not in forbidden]
    for i,x in enumerate(rest):
        if len(rest)-i+len(A)<10:break
        yield from extend(A+[x],rest[i+1:])
caps=list(extend(axes,[x for x in P if x not in axes]))
assert len(caps)==24
for O in caps:
    OS=set(O)
    # The full physical footprints of the ten cross secants through each center.
    masks={t:[(1<<index[add(t,s)])|(1<<index[add(t,neg(s))]) for s in O] for t in V}
    counts=Counter()
    for T in combinations(range(10),7):
        m=sum(masks[Z][i] for i in T)
        A=[]
        for t in V:
            if t==Z or norm(t) in OS:continue
            allowed=[n for n in masks[t] if not n&m]
            for pack in combinations(allowed,7):
                A.append((t,sum(pack)))
        assert len(A)==10
        counts['offsets']+=len(A)
        for (t,n),(u,q) in combinations(A,2):
            if t==u or norm(add(t,neg(u))) in OS or n&q:continue
            counts['compatible']+=1
            if add(t,u)!=Z:counts['noncollinear']+=1
    assert counts==Counter(offsets=1200,compatible=240)
    print(dict(counts))
print('caps=24 offsets=28800 compatible=5760 noncollinear=0')
