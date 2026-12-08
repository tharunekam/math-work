from math import comb, isqrt
from functools import lru_cache
from check import f

@lru_cache(None)
def divisors(x):
    d=set()
    for a in range(1,isqrt(x)+1):
        if x%a==0: d.update((a,x//a))
    return tuple(sorted(d))

@lru_cache(None)
def R(x,y):
    # Binomial surrogate, not actual classical Ramsey values.
    return comb(x+y,x)-1

@lru_cache(None)
def g(m,L): return f(max(1,m-L))

@lru_cache(None)
def h(m,L):
    e=g(m,L)
    return 7**e,4**e


def build(M,N):
    L=max(6,M-2); D=M-1
    def V(x,y):
        a,b=h(min(x,y),L)
        return max(x*y,R(min(x,M-1),y),R(x,min(y,M-1)),(a+b-1)//b-1)
    W=[[0]*(N+1) for _ in range(N+1)]
    for x in range(1,N+1):
        for y in range(1,N+1):
            product=max((W[a][b]*W[x//a][y//b] for a in divisors(x) for b in divisors(y)
                         if (a,b)!=(1,1) and (a,b)!=(x,y)),default=0)
            W[x][y]=max(V(x,y),product,max((W[a][y]+W[x-a][y] for a in range(1,x)),default=0),
                        max((W[x][b]+W[x][y-b] for b in range(1,y)),default=0))
    entries=splits=products=unit=0
    for x in range(1,N+1):
        for y in range(1,N+1):
            w=W[x][y]; a,b=h(min(x,y),L)
            assert V(x,y)<=w and w*b<=(x*y)**D*a
            assert w==W[y][x]
            assert w<=W[x-1][y]+W[x][y-1]+1
            assert w<=R(x,y)
            if min(x,y)<=M-1: assert w==R(x,y)
            for u in range(x+1): assert W[u][y]+W[x-u][y]<=w; splits+=1
            for v in range(y+1): assert W[x][v]+W[x][y-v]<=w; splits+=1
            for u in divisors(x):
                for v in divisors(y):
                    assert W[u][v]*W[x//u][y//v]<=w; products+=1
            if x-1>=3*N//4 and y>=3*N//4:
                assert w+1<=2*(W[x-1][y]+1); unit+=1
            entries+=1
    return entries,splits,products,unit


def main():
    total=[0]*4
    for M in (2,4,9):
        counts=build(M,128)
        print(M,counts)
        total=[a+b for a,b in zip(total,counts)]
    print('PASS:',total,'entries, splits, products, comparable-range unit bounds')

if __name__=='__main__': main()
