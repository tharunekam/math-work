from itertools import product
from math import gcd, prod
from functools import reduce
A=[(-10,-2),(-2,8),(-2,4),(8,7),(10,2)]
B=[(-15,-7),(11,6),(15,7),(-14,-3),(-11,-6)]
ps=[13,37,109,337]
S={1,3,4,9,10,12}
def N(x,y):
    return ((2*x-y)**2+3*y*y)//4
def dist(a,b):
    return N(a[0]-b[0],a[1]-b[1])
L=sorted({dist(a,b) for a,b in product(A,B)})
assert len(A)==len(B)==5 and len(set(A+B))==10
assert L==[13,25,49,91,109,133,147,151,199,247,283,307,337,364,403,481]
assert reduce(gcd,L)==1 and all(any(l%p==0 for l in L) for p in ps)
assert max(N(*x) for x in A+B)==169 and 4*169<prod(ps)
assert all(((x+3*y)%13 in S)!=((x+9*y)%13 in S) for x,y in A+B)
pin=A[0]; u0=(pin[0]+3*pin[1])%13; v0=(pin[0]+9*pin[1])%13
local=[(u,v) for u,v in product(range(13),repeat=2) if ((u in S)!=(v in S)) and (u-u0)*(v-v0)%13==25%13]
assert len(local)==3 and dist(pin,B[0])==25
assert 13**4>5**5
print('Complete 5x5 squared matrix:',[[dist(a,b) for b in B] for a in A]); print('Palette:',L); print('Split residues of pin:',(u0,v0),'eligible label-25 residues:',local); print('Certificate:',13**4,'>',5**5);print('primitive, all selected primes active, radius squared 169, exact p13 strip membership')
