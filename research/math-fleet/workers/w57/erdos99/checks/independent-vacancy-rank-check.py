import itertools as it
import json
import math
import random
import sys

AXES = ((1, 0), (0, 1), (-1, 1))
DIRS = AXES + tuple((-x, -y) for x, y in AXES)

def add(p, q): return (p[0]+q[0], p[1]+q[1])
def sub(p, q): return (p[0]-q[0], p[1]-q[1])
def scale(k, p): return (k*p[0], k*p[1])
def norm2(p): return p[0]**2+p[0]*p[1]+p[1]**2

def ball(r):
    return [(i,j) for i in range(-r,r+1) for j in range(-r,r+1)
            if max(abs(i),abs(j),abs(i+j)) <= r]

def independent(V):
    return all(norm2(sub(p,q)) != 1 for p,q in it.combinations(V,2))

def rank(rows, n):
    A = [list(row) for row in rows if any(row)]
    k = 0
    for j in range(n):
        pivot = next((i for i in range(k,len(A)) if A[i][j]), None)
        if pivot is None: continue
        A[k], A[pivot] = A[pivot], A[k]
        for i in range(k+1,len(A)):
            if A[i][j]:
                a,b = A[k][j],A[i][j]
                A[i] = [a*x-b*y for x,y in zip(A[i],A[k])]
                g = math.gcd(*A[i])
                if g: A[i] = [x//g for x in A[i]]
        k += 1
        if k == len(A): break
    return k

def interval_matrix(V):
    intervals = []
    incidence = {}
    for axis,d in enumerate(AXES):
        lines = {}
        for p in V:
            lines.setdefault(d[0]*p[1]-d[1]*p[0],[]).append(p)
        for points in lines.values():
            points.sort(key=lambda p: d[0]*p[0]+d[1]*p[1])
            for p,q in zip(points,points[1:]):
                k = next(sub(q,p)[i]//d[i] for i in range(2) if d[i])
                assert k >= 2 and add(p,scale(k,d)) == q
                idx = len(intervals)
                intervals.append((axis,p,q,k))
                for j in range(1,k):
                    s = add(p,scale(j,d))
                    assert s not in V and axis not in incidence.get(s,{})
                    incidence.setdefault(s,{})[axis] = idx
    n = len(intervals)
    rows = []
    for inc in incidence.values():
        row = [0]*n
        for axis,j in inc.items(): row[j] = (-1,1,-1)[axis]
        rows.append(row)
    return intervals,incidence,rows

def nullity(V, crosscheck=False):
    I,P,A = interval_matrix(V)
    n = len(I)
    assert n <= len(V)*(len(V)-1)//2
    d = n-rank(A,n)
    if crosscheck:
        # Independent compact-support edge matrix on all potential moving sites.
        # Coordinates are projections onto a,b; the third equals B-A.
        idx = {p:i for i,p in enumerate(P)}
        edges = set()
        for p in P:
            for e in DIRS:
                q = add(p,e)
                if q not in V: edges.add(tuple(sorted((p,q))))
        rows = []
        for p,q in edges:
            delta = sub(q,p)
            axis = next(i for i,e in enumerate(AXES) if delta in (e,scale(-1,e)))
            row = [0]*(2*len(P))
            for s,sgn in ((p,-1),(q,1)):
                if s in idx:
                    for j,val in enumerate(((1,0),(0,1),(-1,1))[axis]):
                        row[2*idx[s]+j] += sgn*val
            rows.append(row)
        assert 2*len(P)-rank(rows,2*len(P)) == d
    return d

def main():
    counts = {str(k):0 for k in range(7)}
    flexible = {str(k):0 for k in range(7)}
    crosschecks = 0
    points = ball(2)
    for k in range(7):
        for holes in it.combinations(points,k):
            if not independent(holes): continue
            V=set(holes)
            cross = counts[str(k)] < 30
            d=nullity(V,cross)
            crosschecks += cross
            counts[str(k)] += 1
            flexible[str(k)] += bool(d)
            if k<=5: assert d==0
    rng=random.Random(57)
    random_cases=0
    for k in range(1,6):
        for _ in range(100):
            V=set()
            while len(V)<k:
                p=(rng.randrange(-12,13),rng.randrange(-12,13))
                if p not in V and all(norm2(sub(p,q))!=1 for q in V): V.add(p)
            assert nullity(V,True)==0
            random_cases+=1
            crosschecks+=1
    # Six outer holes; the center stays occupied. Integer velocities sqrt(3)*Jp.
    V={p for p in points if norm2(p)==3}
    U={p:(-p[0]-2*p[1],2*p[0]+p[1]) for p in DIRS}
    assert len(V)==6 and independent(V) and (0,0) not in V
    assert nullity(V,True)>0
    crosschecks+=1
    pair_tests=0
    for k in (5,7,11,31,101,1001):
        # t=1/k. For distant points, sqrt(3)-2sqrt(3)/k > 1 for k>=5.
        assert 3*(k-2)**2>k*k
        for p in U:
            for q in ball(5):
                if p==q or q in V: continue
                d=sub(p,q)
                z=sub(U[p],U.get(q,(0,0)))
                assert norm2(add(scale(k,d),z))>=k*k
                if norm2(d)==1: assert norm2(add(d,z))==1+norm2(z)
                pair_tests+=1
    result={'python':sys.version.split()[0], 'radius2_independent_patterns':counts,
            'radius2_flexible_patterns':flexible,'wide_random_patterns':random_cases,
            'direct_edge_rank_crosschecks':crosschecks,'six_vacancy_example_nullity':nullity(V),
            'exact_separation_pair_tests':pair_tests,'exit':0,
            'scope':'Finite integer rank and separation tests; not a proof of the general threshold or optimizer geometry.'}
    print(json.dumps(result,indent=2))

if __name__=='__main__': main()
