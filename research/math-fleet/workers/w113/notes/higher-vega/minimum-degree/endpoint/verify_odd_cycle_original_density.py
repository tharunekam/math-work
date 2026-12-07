"""Certify odd-cycle physical half templates and the sharp finite regular endpoint."""
from fractions import Fraction as F
from itertools import product
from math import prod
import json
import random


def adjacent(i,j,length):
    return (i-j) % length in (1,length-1)


def verify_templates(weights):
    length, total = len(weights), sum(weights)
    assert length >= 3 and length%2
    choices = [[] for _ in range(length)]
    gaps = []
    for j in range(length):
        left = {(j+k)%length for k in range(1,length,2)}
        right = {(j+k)%length for k in range(2,length,2)}
        assert not left & right and left | right == set(range(length))-{j}
        a,b = [F(total,2)-sum(weights[i] for i in part) for part in (left,right)]
        if min(a,b) <= 0:
            return None
        assert a+b == weights[j]
        gaps.append((a-b)**2/(a*b))
        for part,slack in ((left,a),(right,b)):
            nb, = [v for v in part if adjacent(j,v,length)]
            e = nb if (nb+1)%length == j else j
            r = slack/weights[j]
            assert 0 < r < 1
            assert all(not adjacent(i,h,length) for i in part for h in part)
            choices[e].append((part,j,r))
    assert all(len(q)==2 for q in choices)
    assert sum(1/r for q in choices for _,_,r in q) == 4*length+sum(gaps)
    assert 2*sum(1/min(o[2] for o in q) for q in choices) >= 4*length+sum(gaps)
    assert (sum(gaps)==0) == (len(set(weights))==1)
    assert prod(r for q in choices for _,_,r in q) <= F(1,4)**length
    h = [F(w,total)-F(1,length) for w in weights]
    assert 2*sum(h[i]*h[i-1] for i in range(length)) <= sum(map(abs,h))**2/4
    return choices


def original_graph_test(rng, weights, choices):
    length=len(weights)
    color = [i for i,w in enumerate(weights) for _ in range(w)]
    pairs = [(u,v) for u in range(len(color)) for v in range(u)
             if adjacent(color[u],color[v],length) and rng.randrange(7) not in (0,1)]
    edge = [sum({color[u],color[v]}=={i,(i+1)%length} for u,v in pairs) for i in range(length)]
    energies=[]
    for k,options in enumerate(choices):
        for part,j,r in options:
            fill = [F(1) if c in part else r if c==j else F(0) for c in color]
            assert sum(fill)==F(len(color),2)
            cost = sum(fill[u]*fill[v] for u,v in pairs)
            assert cost == r*edge[k]
            energies.append(cost)
    assert min(energies) <= F(len(pairs),2*length)
    assert min(energies) <= F(len(color)**2,2*length**2)
    assert (2*min(energies))**length <= prod(edge)
    x=2*length**2*min(energies)/len(color)**2
    z=[F(length*w,len(color))-1 for w in weights]
    residual=[2*z[i]+x*(z[i-1]+z[(i+1)%length])+2*(1-x) for i in range(length)]
    assert min(residual)>=0 and sum(residual)==2*length*(1-x)
    assert sum((r-2*(1-x))**2 for r in residual) <= 4*length*(length-1)*(1-x)**2
    return len(energies)


def direct_product():
    colour_size = 6
    physical = [[(i,a) for a in range(colour_size)] for i in range(5)]
    edges = [((i,a),((i+1)%5,b)) for i in range(5)
             for a in range(colour_size) for b in range(colour_size) if a!=b]
    assert len(edges)==150
    assert all(sum(v in e for e in edges)==10 for row in physical for v in row)
    best = 151
    profiles = 0
    counts = {}
    for a in product(range(7),repeat=5):
        if sum(a)!=15:
            continue
        profiles += 1
        lo = sum(a[i]*a[i-1]-min(a[i],a[i-1]) for i in range(5))
        half = {(i,x) for i in range(5) for x in range(a[i])}
        assert len(half)==15
        assert lo == sum(u in half and v in half for u,v in edges)
        best = min(best,lo)
        counts[lo] = counts.get(lo,0)+1
    assert best == 15
    return dict(vertices=30, degree=10, edges=150, half_size=15,
                occupancy_profiles=profiles, attaining_profiles=counts[best],
                minimum=best, normalized_density='1/3', normalized_half_minimum='1/60')


def main():
    rng=random.Random(689)
    families={5:list(product(range(1,6),repeat=5))}
    for length in (3,7,9,11,13):
        families[length]=[[rng.randrange(2,6) for _ in range(length)] for _ in range(200)]
        families[length].append([3]*length)
    tests={}
    for length,profiles in sorted(families.items()):
        positive,physical=0,0
        for w in profiles:
            choices=verify_templates(w)
            if choices is None:
                continue
            positive+=1
            if rng.randrange(12)==0 or len(set(w))==1:
                physical+=original_graph_test(rng,w,choices)
        tests[length]=dict(profiles=len(profiles),positive_slacks=positive,
                           original_half_templates=physical)
    print(json.dumps(dict(odd_cycles=tests,finite_sharp_endpoint=direct_product()),
                     indent=2,sort_keys=True))


if __name__=='__main__':
    main()
