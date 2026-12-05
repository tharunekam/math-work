"""Exact direction/ordering utilities from the W126 Kalbfleisch–Stanton projective search."""
from itertools import combinations
from random import Random

POINTS = ((30,129),(13,122),(46,137),(61,147),(183,118),(151,135),(167,126),(139,142),
          (106,78),(105,53),(105,63),(98,34),(97,19),(95,0),(0,117),(197,112))
def det(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
orient = {(a,b,c): det(POINTS[a],POINTS[b],POINTS[c])>0 for a in range(16)
          for b in range(16) for c in range(16) if len({a,b,c})==3}
rng = Random(20261205)
def views():
    for x,y in POINTS:
        for dx,dy in ((a,b) for a in [-100,-23,-4,0,7,27,150] for b in [-75,-16,-3,0,8,30,90] if a or b):
            yield (x*128+dx,y*128+dy,128)
    for i in range(42000):
        if i%2:
            yield (rng.randint(-1000,2600),rng.randint(-1000,2300),10)
        else:
            x,y=POINTS[rng.randrange(16)]
            yield (x*1000+rng.randint(-27000,27000),y*1000+rng.randint(-27000,27000),1000)

def projection(mx,my,den):
    vs=[(x*den-mx,y*den-my) for x,y in POINTS]
    # Each extreme supporting ray at the center gives a separating half-plane.
    # Rotate slightly from it to give every input point a positive denominator.
    for x,y in vs:
        for s in (-1,1):
            a=-s*y*10**12+x;b=s*x*10**12+y
            zs=[a*u+b*v for u,v in vs]
            if min(zs)<=0:continue
            numer=[a*v-b*u for u,v in vs]
            order=sorted(range(16),key=lambda i:numer[i]/zs[i])
            if any(numer[i]*zs[j]>=numer[j]*zs[i] for i,j in zip(order,order[1:])):continue
            return order,a,b
    return None

def bad_masks(order,sign):
    # Only a cap or cup creates a monochromatic five in a planar projection.
    result=(1<<16)-1
    for idx in combinations(order,5):
        if all(orient[t]==sign for t in zip(idx,idx[1:],idx[2:])):
            result &= sum(1<<x for x in idx)
            if not result:break
    return result

