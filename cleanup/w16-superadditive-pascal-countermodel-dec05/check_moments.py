from math import comb,isqrt
from functools import lru_cache
@lru_cache(None)
def f(n):
    N=1
    while 4*N<=n: N*=4
    return 2*(N-1)//3+min(n-N,N)+max(n-2*N,0)//2
@lru_cache(None)
def divisors(x):
    d=set()
    for a in range(1,isqrt(x)+1):
        if x%a==0:d.update((a,x//a))
    return tuple(sorted(d))
@lru_cache(None)
def R(x,y):return comb(x+y,x)-1
@lru_cache(None)
def E(m,L):
    e=f(max(1,m-L));a,b=7**e,4**e
    return (a+b-1)//b-1

def model(M,N):
    L=max(6,M-2)
    W=[[0]*(N+1) for _ in range(N+1)]
    for x in range(1,N+1):
        for y in range(1,N+1):
            base=max(x*y,R(min(x,M-1),y),R(x,min(y,M-1)),E(min(x,y),L))
            prod=max((W[a][b]*W[x//a][y//b] for a in divisors(x) for b in divisors(y) if (a,b)!=(1,1) and (a,b)!=(x,y)),default=0)
            W[x][y]=max(base,prod,max((W[a][y]+W[x-a][y] for a in range(1,x)),default=0),max((W[x][b]+W[x][y-b] for b in range(1,y)),default=0))
    return W

def check(M,limit):
    W=model(M,limit)
    cases=finite=0;failures=[];strong_failures=[]
    for n in range(1,limit+1):
        N=W[n][n]
        for s in range(2,n+2):
            A=W[s-1][n];B=W[max(0,n-s)][n]
            # For q>=max(1,cut), first term alone handles inequality.
            cut=1
            while (1<<cut)*A<N:cut+=1
            assert (1<<cut)*A>=N
            cases+=1
            C=comb(N,s)
            for q in range(cut):
                lhs=N*(N-1)**q
                rhs=(1<<max(0,q-1))*(2*A*N**q+C*B**q)
                finite+=1
                if lhs>rhs:failures.append((n,s,q))
                # Stronger, real 2^(q-1) even for q=0, with lhs N^(q+1)
                if 2*N**(q+1)>(1<<q)*(2*A*N**q+C*B**q):strong_failures.append((n,s,q))
    return dict(M=M,limit=limit,s_pairs=cases,explicit_moments=finite,failures=failures,strong_failures=strong_failures)
if __name__=='__main__':
    import json
    for m in (2,4,9):
        print(json.dumps(check(m,128)))
