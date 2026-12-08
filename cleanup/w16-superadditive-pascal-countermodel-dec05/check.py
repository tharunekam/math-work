from math import comb
from functools import lru_cache

@lru_cache(None)
def f(n):
    assert n >= 1
    N=1
    while 4*N<=n: N*=4
    return 2*(N-1)//3+min(n-N,N)+max(n-2*N,0)//2

@lru_cache(None)
def e(t):
    p=f(t); a,b=7**p,4**p
    return (a+b-1)//b-1

@lru_cache(None)
def R(x,y):
    # Surrogate for R(x+1,y+1)-1, NOT actual classical Ramsey numbers.
    return comb(x+y,x)-1


def build(M,N):
    def v(x,y):
        return max(x*y,R(min(x,M-1),y),R(x,min(y,M-1)),e(max(1,min(x,y)-M+2)))
    W=[[0]*(N+1) for _ in range(N+1)]
    checked=0
    for x in range(1,N+1):
        for y in range(1,N+1):
            W[x][y]=max(v(x,y),max((W[i][y]+W[x-i][y] for i in range(1,x)),default=0),max((W[x][j]+W[x][y-j] for j in range(1,y)),default=0))
    for x in range(1,N+1):
        for y in range(1,N+1):
            w=W[x][y]
            assert v(x,y)<=w<=x*y*v(x,y)
            assert w==W[y][x]
            assert w<=W[x-1][y]+W[x][y-1]+1
            assert w<=R(x,y)
            assert w>=W[x-1][y] and w>=W[x][y-1]
            if min(x,y)<=M-1: assert w==R(x,y)
            for i in range(x+1):
                assert w>=W[i][y]+W[x-i][y]; checked+=1
            for j in range(y+1):
                assert w>=W[x][j]+W[x][y-j]; checked+=1
    return N*N,checked,W


def main():
    entries=inequalities=0
    for M in (2,4,9):
        a,b,W=build(M,128)
        entries+=a; inequalities+=b
        # Finite examples, not the asymptotic proof.
        near=0
        for x in range(65,129):
            for y in range(65,129):
                assert W[x][y]+1<=2*(W[x-1][y]+1)
                near+=1
        print(f'M={M}: {a} entries, {b} split inequalities, {near} near-diagonal unit bounds')
    for j in range(11):
        N=4**j
        assert 3*f(N)==2*(N-1)
        assert 3*f(2*N)==5*N-2
    for t in range(2,1000):
        assert 0<=f(t)-f(t-1)<=1
        assert e(t)+1<=2*(e(t-1)+1)
        if f(t-1)>=5:
            # 7/4 * (7/4)^5 / ((7/4)^5-1) < 19/10
            assert 10*e(t)<=19*e(t-1)
    print(f'PASS: {entries} entries, {inequalities} split inequalities, 12288 near-diagonal bounds, 22 endpoint identities, 998 exponent steps')

if __name__=='__main__': main()
