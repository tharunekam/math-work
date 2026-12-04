"""Exact independent checks of two barriers; neither is a counterexample."""
from collections import Counter
from itertools import combinations
import json
import sympy as s

cases = [
    (7, [(4,3),(2,5),(6,0),(6,5),(5,3)],
     [8,16,16,1,46,16,11,50,16,11],
     [2,-8,-2,10,3,-2,20,7,-8,5]),
    (11, [(5,3),(1,4),(4,0),(0,3),(2,0)],
     [15,31,25,45,45,5,45,31,4,25],
     [13,5,15,-15,-6,15,-7,-8,5,6]),
]
out=[]
for D,points,want_dist,want_area in cases:
    def norm(v):
        x,y=v
        return x*x+x*y+(D+1)//4*y*y
    def sub(a,b): return (a[0]-b[0],a[1]-b[1])
    distances={ij:norm(sub(points[ij[0]],points[ij[1]])) for ij in combinations(range(5),2)}
    areas=[]
    for i,j,k in combinations(range(5),3):
        u,v=sub(points[j],points[i]),sub(points[k],points[i])
        areas.append(u[0]*v[1]-u[1]*v[0])
    assert list(distances.values()) == want_dist
    assert areas == want_area and all(areas)
    edges=set()
    for pin in range(5):
        for a,b in combinations([i for i in range(5) if i!=pin],2):
            if distances[tuple(sorted((pin,a)))] == distances[tuple(sorted((pin,b)))]:
                edges.add((a,b))
    reached={0}
    while True:
        enlarged=reached|{v for e in edges if reached.intersection(e) for v in e}
        if enlarged==reached: break
        reached=enlarged
    assert len(reached)==5 and len(set(distances.values()))==6
    out.append({'D':D,'squared_distances':want_dist,'signed_area_determinants':areas,
                'isosceles_base_edges':sorted(edges),'base_graph_connected':True})

t=s.symbols('t')
phi=s.Poly(s.cyclotomic_poly(36,t),t,domain=s.QQ)
def red(v): return s.Poly(v,t,domain=s.QQ).rem(phi).as_expr()
def conj(v): return red(s.expand(v).subs(t,t**35))
points=[s.Integer(0),t,t**7,s.Integer(1),1+t,1+t**7]
norms=[]
for a,b in combinations(points,2):
    u=red(a-b)
    assert u!=0 and abs(s.resultant(phi.as_expr(),u,t))==1
    norms.append(red(u*conj(u)))
for a,b,c in combinations(points,3):
    u,v=red(b-a),red(c-a)
    assert red(u*conj(v)-conj(u)*v)!=0
counts=Counter(norms)
assert counts[s.Integer(1)]==9 and len(counts)==7
expected={s.Integer(1)}
for k in (1,5,7):
    expected.add(red(2+t**k+conj(t**k)))
    expected.add(red(2-t**k-conj(t**k)))
assert set(counts)==expected
out.append({'cyclotomic_order':36,'sites':6,'distinct_squared_distances':7,
            'unit_distance_edges':9,'all_fifteen_complex_differences_are_units':True,
            'all_twenty_area_tests_nonzero':True,'palette':sorted(map(str,counts))})
print(json.dumps({'checks':out,'counterexample_to_original':False},indent=2))
