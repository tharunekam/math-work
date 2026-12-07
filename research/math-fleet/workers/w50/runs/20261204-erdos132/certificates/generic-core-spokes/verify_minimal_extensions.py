"""Exact membership test for an additional point to a one-equality generic core."""
from itertools import product

adjacent = [(0,0),(2,0),(1,5),(7,13),(23,31)]
disjoint = [(0,0),(5,0),(23,31),(26,35),(53,89)]

def ds(p,q):
    return (p[0]-q[0])**2+(p[1]-q[1])**2

def line(p,q,diff):
    return 2*(q[0]-p[0]),2*(q[1]-p[1]),ds(q,(0,0))-ds(p,(0,0))+diff

for mode,all_points,orders in [('adjacent',adjacent,[3,4,5]),('disjoint',disjoint,[4,5])]:
    for m in orders:
        P=all_points[:m]
        L={ds(P[i],P[j]) for i in range(m) for j in range(i)}
        assert len(L)==m*(m-1)//2-1
        for u,v,w in product(L,repeat=3):
            a,b,c=line(P[0],P[1],u-v)
            e,f,g=line(P[0],P[2],u-w)
            x,y,t=c*f-b*g,a*g-c*e,a*f-b*e
            assert t
            def measure(i):
                return (x-t*P[i][0])**2+(y-t*P[i][1])**2
            assert (measure(0)!=u*t*t or
                    any(all(measure(i)!=d*t*t for d in L) for i in range(m)))
        print(mode, m, sorted(L), len(L)**3, 'all excluded')
