from fractions import Fraction as Q
from itertools import combinations, product
import json

theta = Q(1,800000)
b = 20*theta
D = 11*theta
assert 5*(Q(1,5)+b)/(Q(1,10)-40*theta) < 11
assert (Q(1,10)-b)**2 > 16*D
assert (Q(1,10)-b-Q(11,125))**2 > 9*D
assert Q(1,10)-b>Q(11,125)
assert Q(1,25) < Q(1,10)-b
assert 20*35700**2==25489800000
assert Q(1,50)**2/(2*(1+Q(1,50)))==Q(1,5100)
# Base labels 0,1,1,2,3,4 followed by the exceptional pair.
colors=[0,1,1,2,3,4]
E={tuple(sorted((i,j))) for i,j in combinations(range(6),2) if (colors[i]-colors[j])%5 in (1,4)}
E |= {(1,6),(5,6),(2,7),(4,7),(6,7)}
assert not any(all(tuple(sorted((i,j))) in E for i,j in combinations(c,2)) for c in combinations(range(8),3))
def can_map():
    a=[]
    def visit():
        if len(a)==8:return True
        i=len(a)
        for label in range(5) if i else [0]:
            if all((j,i) not in E or (s-label)%5 in (1,4) for j,s in enumerate(a)):
                a.append(label)
                if visit():return True
                a.pop()
        return False
    return visit()
assert not can_map()
m=0
for j in range(13,151):
    t=Q(1,j);w=(1-2*t)/5
    p=[w,w/2,w/2,w,w,w,t,t]
    def deg(i):
        return sum(p[v if u==i else u] for u,v in E if i in (u,v))
    assert min(map(deg,range(8)))==Q(3,10)+2*t/5
    assert (1-2*t)*(Q(1,50)-6*t/25) >= Q(1,50)-7*t/25
    m+=1
print(json.dumps(dict(approximation_radius='1/1274490000',one_sided_radius='1/25489800000',
                       inverse_threshold='3/10+155theta',finite_example_parameters=m,
                       example_triangle_free=True,example_maps_to_five_cycle=False),sort_keys=True))
