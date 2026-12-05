from itertools import combinations, product
from random import Random
from collections import Counter
from functools import reduce
from operator import xor

# Square masks, with u=1 and v=2.
T = {k: [] for k in 'abpqdf'}
for m in range(1,16):
    S = {i for i in range(4) if m >> i & 1}
    n = len(S)
    ub = sum((i^1) not in S for i in S)
    vb = sum((i^2) not in S for i in S)
    k = {1:'a',3:'b',4:'f'}.get(n)
    if n == 2: k = 'p' if ub == 0 else 'q' if vb == 0 else 'd'
    T[k].append(m)

def patterns(U,V):
    return [x for x in product(range(4),repeat=6)
            if (lambda a,b,p,q,d,f:
              a+b+2*(q+d)==U and a+b+2*(p+d)==V and
              a+3*b+2*(p+q+d)+4*f==15)(*x)]

def edges(A,u):
    return [x for x in sorted(A) if x < (x^u) and (x^u) in A]

def six_dep(A,u):
    return any(reduce(xor,C,0) in (0,u) for C in combinations(edges(A,u),6))

rng=Random(16315)
counts=Counter()
for U,V in [(3,3),(1,3),(1,1)]:
    for pattern in patterns(U,V):
        kinds=[k for k,n in zip('abpqdf',pattern) for _ in range(n)]
        for _ in range(3000):
            labels=rng.sample(range(32),len(kinds))
            A=set()
            for l,k in zip(labels,kinds):
                m=rng.choice(T[k])
                A.update(4*l+i for i in range(4) if m>>i&1)
            assert len(A)==15 and len(edges(A,1))==(15-U)//2 and len(edges(A,2))==(15-V)//2
            assert not six_dep(A,2), (U,V,pattern,A)
            if U==V: assert not six_dep(A,1), (U,V,pattern,A)
            counts[f'{U},{V}']+=1
print(dict(sorted(counts.items())))
