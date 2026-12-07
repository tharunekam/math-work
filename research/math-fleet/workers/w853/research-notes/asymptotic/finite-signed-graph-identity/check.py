from fractions import Fraction
from math import prod,factorial
from itertools import product,permutations
from functools import lru_cache

def partitions(k):
    def walk(j,groups):
        if j==k:
            if all(len(g)>=2 for g in groups):yield groups
            return
        for i in range(len(groups)):
            yield from walk(j+1,groups[:i]+(groups[i]+(j,),)+groups[i+1:])
        yield from walk(j+1,groups+((j,),))
    return list(walk(0,()))

def pencil(B):
    n=len(B);states={0:[1]}
    for i in range(n):
        nxt={}
        for mask,v in states.items():
            for j in range(n):
                if (1<<j)&mask: continue
                dest=nxt.setdefault(mask|1<<j,[0]*(len(v)+1))
                for k,t in enumerate(v):dest[k]+=t;dest[k+1]-=n*B[i][j]*t
        states=nxt
    return states[(1<<n)-1]

def multiply(a,b):
    return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]

def test(B):
    n=len(B)
    assert all(sum(row)==0 for row in B) and all(sum(col)==0 for col in zip(*B))
    pol=pencil(B)
    @lru_cache(None)
    def contraction(indices):
        return sum(prod(B[i][j] for i in indices) for j in range(n))
    two=multiply(B,list(zip(*B)));powers=two
    trace=[0]; d=[Fraction(1)]
    for h in range(1,4):
        trace.append(sum(powers[i][i] for i in range(n)))
        d.append(sum(trace[j]*d[h-j] for j in range(1,h+1))/(2*h))
        powers=multiply(powers,two)
    for k in range(1,7):
        par=partitions(k)
        weights={p:prod(factorial(len(c)-1) for c in p) for p in par}
        der=sum(weights.values())
        assert der==sum(all(i!=v for i,v in enumerate(p)) for p in permutations(range(k)))
        signed=paired=0
        for a in par:
            pos={i:g for g,block in enumerate(a) for i in block}
            left=[tuple(t[pos[i]] for i in range(k)) for t in product(range(n),repeat=len(a))]
            for b in par:
                v=sum(prod(contraction(tuple(sorted(t[i] for i in g))) for g in b) for t in left)*weights[a]*weights[b]
                signed+=(-1)**(k-len(a)-len(b))*v
                if len(a)*2==k==len(b)*2:paired+=v
        if k<=n:assert n**k*factorial(n-k)*signed==factorial(k)*pol[k]
        else:assert signed==0
        assert Fraction(paired,factorial(k))==(d[k//2] if k%2==0 else 0)
    return 6
count=0
for n in (3,4,6):
    seed=[[((i*7+j*5+i*j*2+i*i)%13)-6 for j in range(n-1)] for i in range(n-1)]
    seed=[row+[-sum(row)] for row in seed];seed.append([-sum(x) for x in zip(*seed)])
    count+=test(seed)
    count+=test([[seed[i][j]+seed[j][i] for j in range(n)] for i in range(n)])
print(count,'signed graph coefficients and',count,'pure-paired coefficients verified; included centered nonsymmetric kernels and k>n exact cancellation.')
