#!/usr/bin/env python3
"""Exact checks of the infinite strip mode and its finite tapers.
Axial integer coordinates; displacement numerators have common denominator L.
The returned 4*T has integer numerator, where T is longitudinal strain squared.
"""
from fractions import Fraction
import json, sys

DIRS = ((1, 0), (0, 1), (-1, 1))
FULL = DIRS + tuple((-a, -b) for a, b in DIRS)

def vacancy(i, j):
    return 0 <= j <= 3 and i % 3 == (2, 0, 1, 2)[j]

def mode(i, j):
    if (j == 1 and i % 3 == 1) or (j == 2 and i % 3 == 0):
        return (4, -2)
    if j in (1, 2) and i % 3 == 2:
        return (2, 2)
    return (0, 0)

def norm2(p):
    a, b = p
    return a*a + a*b + b*b

def twice_dot(d, z):
    a, b = d
    x, y = z
    return (2*a+b)*x + (a+2*b)*y

def difference(p, q):
    return (q[0]-p[0], q[1]-p[1])

periodic_edges = 0
for i in range(3):
    for j in range(-1, 5):
        for a, b in DIRS:
            if vacancy(i,j):
                assert not vacancy(i+a,j+b)
            if not vacancy(i,j) and not vacancy(i+a,j+b):
                assert twice_dot((a,b), difference(mode(i,j),mode(i+a,j+b))) == 0
                periodic_edges += 1

# Sharpness at axial span four: the six-ring field in axial integer units.
RING = {(-2,1),(-1,-1),(-1,2),(1,-2),(1,1),(2,-1)}
assert all(norm2(difference(x,y)) != 1 for x in RING for y in RING if x != y)
assert all(max(f(i,j) for i,j in RING)-min(f(i,j) for i,j in RING) == 4
           for f in (lambda i,j:i, lambda i,j:j, lambda i,j:i+j))
# sqrt(3) times a physical quarter-turn: (i,j) -> (-i-2j,2i+j).
ring_u = {(i,j):(-i-2*j,2*i+j) for i,j in FULL}
ring_edges = 0
for x, u in ring_u.items():
    for a,b in FULL:
        y=(x[0]+a,x[1]+b)
        if y in RING: continue
        assert twice_dot((a,b),difference(u,ring_u.get(y,(0,0)))) == 0
        ring_edges += 1

cases = []
for L in range(12, 1201, 12):
    V = {(i,j) for i in range(L+1) for j in range(4) if vacancy(i,j)}
    assert all((i+a,j+b) not in V for i,j in V for a,b in FULL)
    def numerator(i,j):
        f=max(0,min(i,L-i))
        a,b=mode(i,j)
        return (f*a,f*b)
    q=t4=edges=0
    for i in range(-1,L+1):
        for j in range(0,4):
            if (i,j) in V: continue
            for a,b in DIRS:
                if (i+a,j+b) in V: continue
                z=difference(numerator(i,j),numerator(i+a,j+b))
                q+=norm2(z)
                t4+=twice_dot((a,b),z)**2
                edges+=1
    Q=Fraction(q,L*L)
    T=Fraction(t4,4*L*L)
    assert Q >= Fraction(L,4)
    assert 0<T<=Fraction(108,L)
    assert Q/T>=Fraction(L*L,432)
    cases.append({'L':L,'vacancies':len(V),'occupied_edges_checked':edges,
                  'Q_occ':str(Q),'T_occ':str(T),'Q_over_T':str(Q/T)})
print(json.dumps({'python':sys.version,'periodic_occupied_edges_checked':periodic_edges,
                  'ring_incident_edge_checks':ring_edges,'finite_tapers':len(cases),
                  'finite_occupied_edge_checks':sum(x['occupied_edges_checked'] for x in cases),
                  'first':cases[0],'last':cases[-1], 'scope':'exact integer and rational checks; not a Lean proof or a nonlinear-flex construction'}, indent=2))
