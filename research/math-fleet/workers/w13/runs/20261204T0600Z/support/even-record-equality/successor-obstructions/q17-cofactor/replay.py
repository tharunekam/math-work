import json
from math import gcd, isqrt, lcm

def tau(n):
    t=1; p=2
    while p*p<=n:
        a=0
        while n%p==0: n//=p; a+=1
        t*=a+1; p+=1 if p==2 else 2
    return t*(2 if n>1 else 1)

def prime(n):
    return n>1 and all(n%i for i in range(2,isqrt(n)+1))

squares=[[m,sorted({17*s*s%m for s in range(m)})] for m in [3,5,7]]
assert squares==[[3,[0,2]],[5,[0,2,3]],[7,[0,3,5,6]]]
cubes=sorted({s**3%7 for s in range(1,7)}); assert cubes==[1,6]
triples=[[a,b,c] for a in range(1,18) for b in range(1,18) for c in range(1,18) if (a+1)*(b+1)*(c+1)<=17]
assert all(max(t)<=3 and sum(x>1 for x in t)<=1 for t in triples)
assert [t for t in triples if 2*(t[0]+1)*(t[1]+1)*(t[2]+1)<=17]==[[1,1,1]]
l,p,u,M=12941,404385026761,49965201001,88604956440
W=360360;L=lcm(W,64,17,19); assert M==W*19*l
assert prime(l) and prime(p) and p%M==u and gcd(u,M)==1
assert 17*2**18>15*19**3 and 18**3<2*17**3
assert 17*2**28>(285*29)**2 and 30**2<2*29**2
k=2*l**4-2; assert k==56092054132818720
rows=[]
for m in [L,W*l,lcm(L,l)]:
    n=(17*pow(30*u,l-1,m)+k)%m
    # Modulus M is not divisible by all of m, but r vanishes at 64 and 17 identically.
    assert n==(17*pow(30*(u+M),l-1,m)+k)%m
    assert n==(17*pow(30*p,l-1,m)+k)%m
    cutoff=2*tau(m)
    fails=[[j,2*tau(gcd(n-j,m)),j+2] for j in range(1,cutoff) if 2*tau(gcd(n-j,m))>j+2]
    rows.append([m,n,cutoff,fails])
assert rows==[[931170240,661620960,2688,[]],[4663418760,860900040,768,[]],[12050274075840,3894815564640,5376,[[15,32,17]]]]
print(json.dumps({'squares':squares,'cubes':cubes,'triples':triples,'prime_seed':[l,p],'progression':[u,M],'gap':k,'sieves':rows},separators=(',',':')))
