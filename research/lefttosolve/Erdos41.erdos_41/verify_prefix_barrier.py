from itertools import combinations, combinations_with_replacement
from math import comb

n=6; Y=8**n; H=8**(n+2)
edges=list(combinations(range(1,n+1),2));index={e:i for i,e in enumerate(edges)}
p=[H*8**(a+b)+8**a+8**b for a,b in edges]
bad=set()
for a in range(1,n+1):
    for b in range(1,n+1):
        for c in range(1,n+1):
            for t in range(1-n,n):
                v=(a,b,c,a+t,b-t,c+t)
                if len(set(v))!=6 or min(v)<1 or max(v)>n:continue
                idx=[index[tuple(sorted((v[i],v[(i+1)%6])))] for i in range(6)]
                bad.add(sum(1<<i for i in idx))

def b3(z):
    return len(set(map(sum,combinations_with_replacement(z,3))))==comb(len(z)+2,3)

passed=0
for mask in range(1<<len(edges)):
    selected=[p[i] for i in range(len(p)) if mask>>i&1]
    assert b3(selected)==all(mask&cycle!=cycle for cycle in bad)
    passed+=1
mask=(1<<len(edges))-1
for cycle in sorted(bad):
    if mask&cycle==cycle:mask^=cycle&-cycle
P=[p[i] for i in range(len(p)) if mask>>i&1]
P=[x-min(P) for x in P]
T=[]
for _ in range(4):
    A=max(T,default=0);L=3*A+4*Y+1;R=3*(A+n*L+Y)+max(P)+1
    block=[R+L*i+8**i for i in range(1,n+1)]
    T.extend(block);assert b3(T)
    for sm in range(1<<n):
        pairs=[a+b for i,(a,b) in enumerate(edges) if mask>>i&1 and sm>>(a-1)&1 and sm>>(b-1)&1]
        if len(pairs)!=len(set(pairs)):
            assert not b3(P+[block[i] for i in range(n) if sm>>i&1])
print(f'{passed} labeled six-vertex graphs; {len(bad)} forbidden colored cycles; four B3 blocks and all 256 retained single-block subsets checked')
