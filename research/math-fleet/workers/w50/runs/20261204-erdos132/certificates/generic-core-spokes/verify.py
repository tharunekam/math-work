"""Integer certificates for the generic-core pin and collision tests."""
from itertools import product
from math import comb

P = [(11,21),(38,62),(86,101),(134,179),(229,281),(331,419),
     (499,587),(701,797),(919,1013)]

def ds(i, j):
    return sum((v-w)**2 for v, w in zip(P[i], P[j]))

def norm(i):
    return sum(x*x for x in P[i])

L = [ds(i,j) for i in range(9) for j in range(i)]
assert len(L) == len(set(L)) == 36
genuine = {(ds(i,0),ds(i,1),ds(i,2)) for i in range(3,9)}
a, b, c = ds(0,1), ds(0,2), ds(0,1)+ds(0,2)-ds(1,2)

def gram(u, v, w):
    x, y = u+a-v, u+b-w
    return u*(4*a*b-c*c) - (b*x*x-c*x*y+a*y*y)

zero = {triple for triple in product(L,repeat=3) if gram(*triple) == 0}
assert zero == genuine
print("three old spokes:",len(L)**3,"tests;",len(zero),"genuine core vertices")

def line(i, j, diff=0):
    return (2*(P[j][0]-P[i][0]),2*(P[j][1]-P[i][1]),norm(j)-norm(i)+diff)

def intersection(l, m):
    a, b, c = l
    u, v, w = m
    out = (c*v-b*w,a*w-c*u,a*v-b*u)
    assert out[2] != 0
    return out

def measure(p, i):
    x,y,t = p
    return (x-t*P[i][0])**2 + (y-t*P[i][1])**2

for u,v in product(L, repeat=2):
    p = intersection(line(0,1,u-v),line(2,3))
    assert measure(p,0) != u*p[2]**2
print("two old spokes and a separate equal pair:",len(L)**2,"obstructions")

for edge in [(1,3),(3,4)]:
    p = intersection(line(1,2),line(*edge))
    assert all(measure(p,0) != u*p[2]**2 for u in L)
print("one old spoke and two independent new equalities:",2*len(L),"obstructions")

for e1,e2,e3 in [((0,1),(0,2),(0,3)),((0,1),(0,2),(3,4)),((0,1),(2,3),(4,5))]:
    p = intersection(line(*e1),line(*e2))
    assert measure(p,e3[0]) != measure(p,e3[1])
print("three independent new equalities:",3,"obstructions")

for h in range(2,151):
    for k in range(151):
        n = h+k
        assert comb(n,2)-(comb(h,2)+k*(h-2)-4*comb(k,2))==5*comb(k,2)+2*k
print("rank-defect arithmetic:",149*151,"checks")
