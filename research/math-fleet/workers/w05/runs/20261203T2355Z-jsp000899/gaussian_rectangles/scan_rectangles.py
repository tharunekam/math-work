"""Exact collision strata for {0,a,ib,a+ib}+t{0,1,i,1+i}.

For independent square-code provenance see the SHA-256 in the receipt.
"""
from collections import Counter
from itertools import combinations, product
import argparse
import hashlib
import json
from pathlib import Path

from exact_collision_v1 import (
    determinant_profile, line_and_discriminant, normalize, squared_profile, wedge,
)


def diff(u,v):
    return tuple(x-y for x,y in zip(u,v))


def hashes():
    here=Path(__file__).parent
    return {name:hashlib.sha256((here/name).read_bytes()).hexdigest()
            for name in ('exact_collision_v1.py','scan_rectangles.py')}


def scan(a,b):
    sites=list(product((0,a),(0,b),(0,1),(0,1)))
    differences={diff(p,q) for p,q in combinations(sites,2)}
    lengths={squared_profile(*v) for v in differences}
    normals=sorted({normalize(diff(p,q)) for p,q in combinations(lengths,2)})
    planes={normalize(wedge(h,k)):(h,k) for h,k in combinations(normals,2)}
    forbidden=sorted({normalize(determinant_profile(diff(x,z),diff(y,z)))
                      for x,y,z in combinations(sites,3)})
    assert (0,0,0,0) not in forbidden
    rank1=Counter(len({wedge(f,h) for f in lengths}) for h in normals)
    rank2=Counter()
    rank2_real=Counter()
    rational=set()
    for W,(h,k) in planes.items():
        ab,ac,ad,bc,bd,cd=W
        def image(f):
            p,q,r,s=f
            return (ab*r-ac*q+bc*p, ab*s-ad*q+bd*p,
                    ac*s-ad*r+cd*p, bc*s-bd*r+cd*q)
        palette_size=len({image(f) for f in lengths})
        rank2[palette_size]+=1
        if any(not any(image(f)) for f in forbidden):
            continue
        line,points=line_and_discriminant(h,k)
        rational.update(points)
        if line is not None:
            rank2_real[palette_size]+=1
    rational_real=Counter()
    for p in rational:
        def evaluate(f):
            return sum(u*v for u,v in zip(p,f))
        if any(not evaluate(f) for f in forbidden):
            continue
        rational_real[len({evaluate(f) for f in lengths})]+=1
    return {'side_lengths':[a,b],'sources':hashes(),'squared_length_profiles':len(lengths),
            'collision_equations':len(normals),'general_position_determinant_profiles':len(forbidden),
            'rank1_quotient_histogram':dict(sorted(rank1.items())),
            'rank2_quotient_histogram':dict(sorted(rank2.items())),
            'rank2_real_irrational_general_position_lines':dict(sorted(rank2_real.items())),
            'rational_parameters_examined_after_line_pruning':len(rational),
            'rational_general_position_parameters_of_collision_rank_at_least_2':dict(sorted(rational_real.items()))}


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('a',type=int)
    parser.add_argument('b',type=int)
    args=parser.parse_args()
    print(json.dumps(scan(args.a,args.b),sort_keys=True))
