"""Verified projective point/plane cover from the graph of x -> x^2 over F_27.
Run with Python 3.10 or newer. Plane and cap conditions are tested separately.
"""
from collections import Counter
from itertools import combinations, product
import json

def add(x,y):
    return sum(((x//p+y//p)%3)*p for p in (1,3,9))
def mul(x,y):
    X=[x//p%3 for p in (1,3,9)]
    Y=[y//p%3 for p in (1,3,9)]
    v=[0]*5
    for i in range(3):
        for j in range(3):v[i+j]+=X[i]*Y[j]
    for k in (4,3):
        v[k-2]+=v[k]
        v[k-3]+=v[k]
    return sum((v[i]%3)*3**i for i in range(3))
def neg(x):return mul(2,x)
def rep(v):
    a,b,c=v
    return min(a+3*b+81*c,(-a)%3+3*neg(b)+81*neg(c))
def aplus(u,v):return ((u[0]+v[0])%3,add(u[1],v[1]),add(u[2],v[2]))
def scale(j,u):return ((j*u[0])%3,mul(j,u[1]),mul(j,u[2]))
def plane(a,b,c):
    return frozenset(rep(aplus(aplus(scale(i,a),scale(j,b)),scale(k,c)))
                     for i,j,k in product(range(3),repeat=3) if i+j+k)
def planar_point(x):return (1,x,mul(x,x))
def infinity(d):return (0,0,mul(d,d))
directions=[x for x in range(1,27) if x<neg(x)]
hosts=[]; classes=[]
for d in directions:
    for x in range(27):
        line=sorted((x,add(x,d),add(x,neg(d))))
        if x!=line[0]:continue
        H=plane(planar_point(x),(0,d,mul(2,mul(x,d))),infinity(d))
        assert len(H)==13
        hosts.append(H);classes.append(d)
assert len(set(hosts))==117
degree=Counter(x for H in hosts for x in H)
cap={rep(planar_point(x)) for x in range(27)}
inf={rep(infinity(d)) for d in directions}
assert len(degree)==1093 and Counter(degree.values())==Counter({1:1053,9:13,13:27})
assert {p for p,d in degree.items() if d==13}==cap
assert {p for p,d in degree.items() if d==9}==inf
assert all(len(H&cap)==3 and len(H&inf)==1 for H in hosts)
assert all(len(h&k)<=1 for h,k in combinations(hosts,2))
def decode(n):return (n%3,(n//3)%27,n//81)
def coplanar_line(p,q):
    P,Q=decode(p),decode(q)
    return {p,q,rep(aplus(P,Q)),rep(aplus(P,scale(2,Q)))}
for H in hosts:
    quad=H&(cap|inf)
    assert all(len(coplanar_line(p,q)&quad)==2 for p,q in combinations(quad,2))
assert len(set.union(*(coplanar_line(p,q) for p,q in combinations(inf,2))))==13
assert sum(1 for p,q,r in combinations(inf,3) if r in coplanar_line(p,q))==52
max_inf_cap=0
for k in range(1,6):
    if any(all(len(coplanar_line(p,q)&set(A))==2 for p,q in combinations(A,2)) for A in combinations(inf,k)):
        max_inf_cap=k
assert max_inf_cap==4 and 4*9+9==45
print(json.dumps({"field":"F_3[t]/(t^3-t-1)","projective_points_covered":len(degree),"vector_hosts":len(hosts),
  "point_degrees":dict(sorted(Counter(degree.values()).items())),"private_points_per_host":9,
  "host_quadrangles_checked":len(hosts),"host_pairs_checked":len(list(combinations(hosts,2))),
  "collinear_triples_among_the_13_infinity_points":52,"largest_cap_at_infinity":max_inf_cap,
  "maximum_retained_hosts_using_the_global_short_cap_condition":45},indent=2))
