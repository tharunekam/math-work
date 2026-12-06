"""Independently audit every impossible triangle signature and every terminal degree row."""
import itertools
import sys
from functools import cache

from five_replay import triangle_possible


@cache
def patterns():
    def walk(n, low, total, squares, row):
        if n==0:
            if total==0 and squares==0:
                yield row
            return
        for u in range(low, 4):
            if n*u<=total and u*u<=squares:
                yield from walk(n-1, u, total-u, squares-u*u, row+(u,))
    result=tuple(walk(16,-3,-5,13,()))
    assert len(result)==8
    return result


def audit_signature(h, exempt):
    for blank in itertools.product(range(2,7),repeat=3):
        types=tuple(sorted(zip(h,blank)))
        for p in patterns():
            assert not triangle_possible(p,types,exempt),(h,blank,exempt,p)


def audit_degrees(record):
    masks,blank=record[:16],record[16:]
    assert len(blank)==16 and sum(blank)==58 and all(2<=b<=6 for b in blank)
    # 5b <= 31-u-(7-h_i) bounds each deviation from above.
    ceilings=[24+m.bit_count()-5*b for m,b in zip(masks,blank)]
    necessary_squares=sum(min(0,upper)**2 for upper in ceilings)
    assert necessary_squares>13, (record,ceilings)
    return necessary_squares


if __name__=='__main__':
    signatures=set()
    degree_costs=[]
    for line in sys.stdin:
        kind,*values=line.split()
        values=tuple(map(int,values))
        if kind=='signature':
            h=values[:3]
            exempt=values[3]
            assert values not in signatures
            signatures.add(values)
            audit_signature(h,exempt)
        else:
            assert kind=='degree'
            degree_costs.append(audit_degrees(values))
    assert len(degree_costs)==3 and signatures
    print(f"Independent exact DP verified {len(signatures)} excluded triangle signatures.")
    print(f"Terminal squared-deviation lower bounds {degree_costs}, budget 13.")
