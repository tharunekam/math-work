from math import gcd
from functools import reduce
A=[(-10,-5),(5,-5),(5,10),(-6,-11),(11,5),(-5,6)]
B=[(-8,-2),(2,-6),(6,8),(-5,-2),(2,-3),(3,5)]
N=lambda x,y:x*x-x*y+y*y
D=sorted({N(x-u,y-v) for x,y in A for u,v in B})
assert len(set(A+B))==12 and D==[7,19,49,64,73,103,124,139,157,193,217,277]
assert reduce(gcd,D)==1
print('complete labels',D,'radius2',max(N(*a) for a in A+B))
print('prime witnesses', {p:[d for d in D if d%p==0] for p in [31,73,139,277]})
