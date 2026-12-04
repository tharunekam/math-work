"""Exact audit and K2,2 search for the normalized rational cube graph.

All arithmetic is in fractions.Fraction or Python integers. A finite exclusion
is only for four normalized axis roots with numerator/denominator <= H.
"""
import argparse
import csv
import itertools
import json
import math
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path


def icbrt(n):
    assert n >= 0
    lo, hi = 0, 1 << ((n.bit_length()+2)//3)
    while lo < hi:
        m = (lo+hi+1)//2
        if m**3 <= n:
            lo = m
        else:
            hi = m-1
    return lo


def rational_cube_root(q):
    if q <= 0:
        return None
    a,b=icbrt(q.numerator),icbrt(q.denominator)
    return F(a,b) if a**3==q.numerator and b**3==q.denominator else None


def verify_and_convert(rows, cols):
    xs=[F(1),*rows];ys=[F(1),*cols]
    cubes=[[x**3+y**3-1 for y in ys] for x in xs]
    roots=[[rational_cube_root(c) for c in row] for row in cubes]
    flat=[x for row in roots for x in row]
    if None in flat or len(set(flat))!=9:
        return None
    scale=math.lcm(*(q.denominator for q in flat))
    integer_grid=[[int(scale*r) for r in row] for row in roots]
    semi=[[integer_grid[(i+j)%3][(i+2*j)%3] for j in range(3)] for i in range(3)]
    totals=[sum(x**3 for x in row) for row in semi]
    totals += [sum(semi[i][j]**3 for i in range(3)) for j in range(3)]
    assert len(set(totals))==1 and all(x>0 for row in semi for x in row)
    assert len({x for row in semi for x in row})==9
    return {'axis_rows':list(map(str,rows)),'axis_cols':list(map(str,cols)),
            'additive_rational_roots':[[str(r) for r in row] for row in roots],
            'integer_semimagic_roots':semi,'common_cube_sum':totals[0]}


def main():
    ap=argparse.ArgumentParser();ap.add_argument('edges');ap.add_argument('--height',type=int)
    ap.add_argument('--brute-check',action='store_true');args=ap.parse_args()
    adjacency=defaultdict(set);edge_set=set()
    with open(args.edges) as f:
        for r in csv.DictReader(f,delimiter='\t'):
            x,y,z=[F(int(r[a]),int(r[b])) for a,b in [('a','b'),('c','d'),('e','f')]]
            assert 1<x<y and x**3+y**3-1==z**3
            if args.height:
                assert max(x.numerator,x.denominator,y.numerator,y.denominator)<=args.height
            assert (x,y) not in edge_set
            edge_set.add((x,y));adjacency[x].add(y);adjacency[y].add(x)
    if args.brute_check:
        assert args.height is not None
        vertices=sorted({F(a,b) for a in range(2,args.height+1) for b in range(1,a)})
        direct={(x,y) for x,y in itertools.combinations(vertices,2)
                if rational_cube_root(x**3+y**3-1) is not None}
        assert direct==edge_set, (len(direct-edge_set),len(edge_set-direct))
    wedges=defaultdict(list);cycles=0;witnesses=[]
    for center in sorted(adjacency):
        for a,b in itertools.combinations(sorted(adjacency[center]),2):
            for previous in wedges[a,b]:
                if len({a,b,center,previous})<4:
                    continue
                cycles+=1
                result=verify_and_convert([a,b],[previous,center])
                if result is not None:witnesses.append(result)
            wedges[a,b].append(center)
    result={'height':args.height,'verified_edges':len(edge_set),'nonisolated_vertices':len(adjacency),
            'four_cycles_counted_twice':cycles,'distinct_positive_witnesses':witnesses,
            'brute_check':args.brute_check,'scope':'four normalized axis-root fractions have height <= H; inner roots unbounded'}
    Path(args.edges+'.audit.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':main()
