from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
import json
def hist(left,right,sign):
    return Counter(a+sign*b for a in left for b in right)
def dot(x,y):
    return sum(v*y.get(k,0) for k,v in x.items())
rows=[[0,4,7,27,32,93,137,212,355,500,667,864],
      [4160,188800,16577,213441,21058,221826,37187,209411,12548,204932],
      [2**k for k in range(16)]]
tests=0
for A in rows:
    for a,b,c in combinations(range(1,len(A)),3):
        blocks=[A[:a],A[a:b],A[b:c],A[c:]]
        for X,Y in combinations(blocks,2):
            assert dot(hist(X,X,-1),hist(Y,Y,-1))==len(X)*len(Y)
            assert dot(hist(X,X,1),hist(Y,Y,1))==0
            tests+=2
        U,V,W,X=blocks
        for sign in (-1,1):
            assert dot(hist(U,V,sign),hist(W,X,sign))==0
            assert dot(hist(U,V,sign),hist(U,V,sign))==len(U)*len(V)
            tests+=2
for u in list(range(2,1001))+[10**12,2**100]:
    J=4096*u*u
    K=1024*u*u
    S=2**42*u**7
    rho=F(1,2*u*J)
    assert 1/J>0
    assert rho*S/(1024*u)==2**19*u**3 >= 2*K+2
    assert F(1,J)+F(32,256**2*u**2)<F(1,1024*u*u)
    assert 2*F(1,512*u*u)==F(1,(16*u)**2)
    assert F(64*256*u*K,1)/(rho*S)==F(1,32*u)
    assert K==(32*u)**2
for K in range(1,80):
    for B in range(2*K+2,8*K+4):
        assert 2*K*((B-1)//K)>=B
print(json.dumps({'disjoint_block_histogram_identities':tests,
                  'parameter_instances':1001,'floor_step_checks':sum(6*k+2 for k in range(1,80)),
                  'universal_scalar_source':'SidonZeroScalar.lean'},indent=2))

