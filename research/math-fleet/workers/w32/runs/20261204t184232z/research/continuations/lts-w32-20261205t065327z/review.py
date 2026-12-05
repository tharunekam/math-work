from math import comb, isqrt, gcd
from functools import reduce
from collections import Counter
L=33; d=505; h=2
blocks=[tuple(p for p in range(lo,hi+1) if p%4==1 and all(p%q for q in range(2,isqrt(p)+1))) for lo,hi in ((5,13),(29,61),(101,241),(401,997))]
A=[(x,y) for x in range(L) for y in range(L) if (x+y)%2==0]
B=[(x,y) for x in range(L) for y in range(L) if (x+y)%2==1]
def N(a,b):return sum((u-v)**2 for u,v in zip(a,b))
def good(s):
    if s==0:return False
    divisor=1;hits=0
    for ps in blocks:
        fs=[p for p in ps if s%p==0];hits+=bool(fs)
        for p in fs:divisor*=p
    return hits>=h and divisor>=d
cache={s:good(s) for s in range(1,2*(L-1)**2+1)}
G=[{i for i,a in enumerate(A) if cache[N(a,b)]} for b in B]
def count(t):
    def f(C,remaining,k):
        if k==0:return comb(len(C),t)
        if len(remaining)<k:return 0
        result=0
        for idx,j in enumerate(remaining):
            if len(remaining)-idx<k:break
            D=C&G[j]
            if len(D)<t:continue
            nxt=[v for v in remaining[idx+1:] if len(D&G[v])>=t] if k>1 else []
            result+=f(D,nxt,k-1)
        return result
    return f(set(range(len(A))),[j for j,s in enumerate(G) if len(s)>=t],t)
print('edges',sum(map(len,G)),'K4,4',count(4),'K5,5',count(5))
a=[(0,2),(1,1),(29,31),(30,30)];b=[(7,24),(8,23),(22,9),(23,8)]
s=Counter(N(x,y) for x in a for y in b)
print('full palette',sorted(s.items()),'gcd',reduce(gcd,s),'all eligible',all(good(v) for v in s),'disjoint',not set(a)&set(b))
print('prime blocks',blocks)
