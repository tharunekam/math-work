"""Outward-interval exclusion for complete regular polygons on two concentric circles.

Orders >= 3; the outer radius is 1 and the inner radius lies strictly between
0 and 1. Other rotations and incomparable orders are excluded by cross
distances alone. No approximate equality is used to reject a putative witness.
"""
import argparse
import json
import math
from collections import Counter
from functools import lru_cache
from mpmath import iv

iv.dps = 45

@lru_cache(None)
def trig_cos(j, denominator):
    # Special angles avoid spurious zero denominators.
    if j == 0:
        return iv.mpf(1)
    if j == denominator:
        return iv.mpf(-1)
    if 2*j == denominator:
        return iv.mpf(0)
    return iv.cos(iv.pi * j / denominator)

@lru_cache(None)
def chord_palette(n):
    return tuple(2-2*trig_cos(2*i,n) for i in range(1,n//2+1))

def shared_diameter(m,n,shift):
    # On the angular grid pi/L, directions modulo pi label distinct origin-lines.
    L=math.lcm(m,n)
    lines=Counter((2*L*i//m)%L for i in range(m))
    lines.update((2*L*j//n+shift)%L for j in range(n))
    return max(lines.values())>=3

def radius_candidates(m,n,shift):
    A=chord_palette(m)
    B=chord_palette(n)
    # Within-ring chord collision. Chords increase strictly with i/m in (0,1/2].
    for i,a in enumerate(A,1):
        for j,b in enumerate(B,1):
            if i*n < j*m:
                yield 'AB', i, j, iv.sqrt(a/b)
    # Both odd: the two within-ring palettes alone can miss the target by one.
    # If none of them coincide, ALL cross distances must occur in their union.
    # Therefore it suffices to consider a collision with the shortest cross chord.
    if m%2 and n%2:
        t=trig_cos(shift,math.lcm(m,n))
        for i,a in enumerate(A,1):
            d=iv.sqrt(a+t*t-1)
            yield 'CA+',i,0,t+d
            if 6*i!=m: # r=0 exactly when a=1 on the minus branch.
                yield 'CA-',i,0,t-d
        for j,b in enumerate(B,1):
            d=iv.sqrt(b+t*t-1)
            yield 'CB+',0,j,1/(t+d)
            if 6*j!=n: # t-d=0 exactly when b=1.
                yield 'CB-',0,j,1/(t-d)

def distinct_lb(values):
    # Greedy maximum collection of pairwise-disjoint closed intervals.
    # Endpoints are stored at directed precision by mpmath's interval library.
    seq=sorted(values,key=lambda x:x.b)
    count=0
    end=None
    for x in seq:
        if end is None or end < x.a:
            end=x.b
            count+=1
    return count

def search(max_order):
    stats=Counter()
    unresolved=[]
    smallest_margin=10000
    for m in range(3,max_order+1):
        for n in range(3,max_order+1):
            if m+n<16:
                continue
            L=math.lcm(m,n)
            target=(m+n)//2
            if (L+1)//2 >= target:
                stats['all_angles_by_cross_count']+=1
                continue
            for shift in (0,1):
                # 2*offset is 0 or 2*pi/L modulo 4*pi/L; cosine angles
                # j*pi/L range through residues of parity shift mod 2L.
                if shared_diameter(m,n,shift):
                    stats['reflection_case_collinear']+=1
                    continue
                Ccos=[trig_cos(j,L) for j in range(shift,L+1,2)]
                if len(Ccos)>=target:
                    stats['reflection_case_cross_count']+=1
                    continue
                stats['reflection_case_requiring_radii']+=1
                for typ,i,j,r in radius_candidates(m,n,shift):
                    if r.b<=0 or r.a>=1:
                        continue
                    assert 0<r.a and r.b<1, (m,n,shift,typ,i,j,r)
                    stats['interval_radius_tests']+=1
                    r2=r*r
                    A=chord_palette(m)
                    B=[r2*b for b in chord_palette(n)]
                    C=[1+r2-2*r*c for c in Ccos]
                    nlb=distinct_lb([*A,*B,*C])
                    smallest_margin=min(smallest_margin,nlb-target)
                    if nlb<target:
                        unresolved.append((m,n,shift,typ,i,j,float(r.mid),nlb,target))
    return {'max_order':max_order,'minimum_total_size':16,'decimal_precision':iv.dps,
        'counts':dict(stats),'smallest_certified_margin_tested':smallest_margin,
        'unresolved':unresolved}

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--max-order',type=int,default=32)
    args=p.parse_args()
    print(json.dumps(search(args.max_order),indent=2))
