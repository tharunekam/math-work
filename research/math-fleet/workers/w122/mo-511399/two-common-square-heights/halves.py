"""Rational halves of chords between three points with the same Kummer image."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import gzip
from itertools import combinations
import json
from math import gcd, isqrt, prod
import sys


def half_coords(coeff, p, q):
    A = prod(coeff)
    B = sum(i*j for i, j in combinations(coeff, 2))
    xp, rp = p
    xq, rq = q
    yp, yq = prod(rp), prod(rq)
    dx = xq-xp
    assert dx > 0
    v = dx*yq
    for dy in (yq-yp, -yq-yp):
        # X(R)=(dy/dx)^2-B-A(xp+xq) in the monic model X=A*x.
        XR_num = (dy*dy-(B+A*(xp+xq))*dx*dx)*yq*yq
        # Ni/v is a square root of X(R)+A/i.
        ns = [(i*(yp//r)*dx-dy*r)*(yq//s) for i,r,s in zip(coeff,rp,rq)]
        h,k,l = ns
        for s,t in ((1,1),(1,-1),(-1,1),(-1,-1)):
            yield XR_num+s*h*k+t*h*l+s*t*k*l, A*v*v


def run(row):
    u,v,aa = row
    ru = {a:isqrt(1+a*u) for a in aa}
    rv = {a:isqrt(1+a*v) for a in aa}
    found = []
    total = 0
    for coeff in combinations(aa,3):
        g = gcd(*coeff)
        key = tuple(a//g for a in coeff)
        points = [(0,(1,1,1)),(g*u,tuple(ru[a] for a in coeff)),
                  (g*v,tuple(rv[a] for a in coeff))]
        marks = {}
        for p,q in combinations(points,2):
            for N,D in half_coords(key,p,q):
                total += 1
                if N <= 8192*D:
                    continue
                x,r = divmod(N,D)
                if r or x in (g*u,g*v):
                    continue
                y2 = prod(1+a*x for a in key)
                y = isqrt(y2)
                assert y*y == y2
                marks[x] = y
        if marks:
            marks.update((x,prod(rs)) for x,rs in points[1:])
            found.append([key,sorted(marks.items())])
            if len(marks)>=6: print('SIX',key,marks,flush=True)
    return {'pair':[u,v], 'rational_halves':total, 'hits':found}


if __name__ == '__main__':
    source,dest = sys.argv[1:]
    with gzip.open(source,'rt') as stream:
        rows=[json.loads(line) for line in stream]
    total=0
    rich={}
    with gzip.open(dest,'wt') as stream, ProcessPoolExecutor(max_workers=2) as pool:
        for row in pool.map(run,rows,chunksize=2):
            print(json.dumps(row,separators=(',',':')),file=stream)
            total+=row['rational_halves']
            for coeff,marks in row['hits']:
                rich.setdefault(tuple(coeff),set()).update(x for x,_ in marks)
    print(json.dumps({'rational_halves':total,'distinct_with_new_large_mark':len(rich),
                      'histogram':Counter(map(len,rich.values()))},sort_keys=True))
