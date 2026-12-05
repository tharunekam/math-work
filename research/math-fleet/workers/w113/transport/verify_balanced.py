"""Exact graph and uniform-margin checks for ExteriorBalanced.md."""
from fractions import Fraction as F
from itertools import combinations
from model import adj
V=range(13)
def edges(subset):
    return [(i,j) for i,j in combinations(sorted(subset),2) if adj(i,j)]
def Qsmall(p):
    return p*(1-p)/8+p*p/25
def Qhigh(p):
    low=(2*p-F(9,25))/3
    return p*(1-p)/8+low*(p/2-low)
T={5,7,9,12}
assert not edges(T) and all(sum(adj(i,j) for j in T)==1 for i in range(5))
for k in range(5):
    a,b,c,d,e=((k+i)%5 for i in range(5))
    assert not adj(a,b) and not adj(c,d) and not adj(d,e)
    assert adj(a,c) and not adj(b,c) and adj(b,e) and not adj(a,e)
for a,b in [(0,1),(2,3)]:
    ext=[i for i in range(5,13) if not adj(a,i) and not adj(b,i)]
    assert len(ext)==6 and len(edges(ext))==7
assert 0<F(4,75)<=F(1,16)
assert Qsmall(F(9,20))==F(3123,80000)<F(1,25)-F(1,5625)
assert F(1,8)-2*F(17,200)*F(9,20)>0
assert F(1,32)<F(1,25)-F(1,5625)
# Equality at three distinct rationals certifies the identity of quadratics.
for p in (F(0),F(1),F(2)):
    assert Qhigh(p)==F(13329,340000)-F(17,72)*(p-F(81,170))**2
assert F(1,25)-F(13329,340000)==F(271,340000)>F(1,5625)
assert 14*F(4,75)**2==F(224,5625)==F(1,25)-F(1,5625)
print('Five cyclic pentagon witnesses, both seven-edge exterior crowns, and uniform gap 1/5625 verified.')
