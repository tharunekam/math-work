"""Exact finite tests of fixed-projection variance and all rainbow hitting sets."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
import json
import random


def projections(m, p):
    edges = list(combinations(range(m), 2))
    for mask in range(1 << len(edges)):
        graph = {(a,b) for i,(a,b) in enumerate(edges) if mask >> i & 1}
        yield graph, p**len(graph)*(1-p)**(len(edges)-len(graph))


def linked(graph, a, b):
    return tuple(sorted((a,b))) in graph


def variance_checks():
    tested = 0
    for coord1,coord2 in [
        ([0,0,1,1],[0,1,0,1]),
        ([0,0,1,2,1,2],[0,1,1,0,2,2]),
        ([0,1,0,1,2,2],[0,1,0,1,2,2]),
        ([0,0,0,1,2,2,1],[2,2,1,1,1,2,0]),
    ]:
        n=len(coord1)
        a,b=Fraction(1,3),Fraction(2,3)
        g1=list(projections(max(coord1)+1,a))
        g2=list(projections(max(coord2)+1,b))
        s1=max(Counter(coord1).values())
        s2=max(Counter(coord2).values())
        overlap=max(Counter(zip(coord1,coord2)).values())
        for u,v in permutations(range(n),2):
            eligible=[x for x in range(n) if x not in (u,v)
                      and coord1[x]!=coord1[u] and coord2[x]!=coord2[v]]
            one=two=Fraction(0)
            for (first,pa),(second,pb) in product(g1,g2):
                w=sum(linked(first,coord1[u],coord1[x]) and linked(second,coord2[v],coord2[x])
                      for x in eligible)
                one+=pa*pb*w
                two+=pa*pb*w*w
            assert one==len(eligible)*a*b
            assert two-one**2<=n*overlap*a*b+n*s1*a*b*b+n*s2*a*a*b
            tested+=1
    return tested


def cover_examples():
    rng=random.Random(165)
    checked=positive=tight=0
    for n,configs in [(3,None),(4,300)]:
        edges=list(combinations(range(n),2))
        size=len(edges)
        numbered={e:i for i,e in enumerate(edges)}
        generation=product(range(1<<size),repeat=3) if configs is None else (
            tuple(rng.randrange(1<<size) for _ in range(3)) for _ in range(configs))
        for graph in generation:
            available=[c*size+i for c in range(3) for i in range(size) if graph[c]>>i&1]
            triangles=[]
            for u,v,w in combinations(range(n),3):
                sides=[numbered[e] for e in [(u,v),(v,w),(u,w)]]
                for colors in permutations(range(3)):
                    assignment=[c*size+e for c,e in zip(colors,sides)]
                    if all(t in available for t in assignment):
                        triangles.append(assignment)
            memberships=sum(mask.bit_count() for mask in graph)
            assert 2*(n-2)*memberships<=4*(n-2)*size+len(triangles)
            incidence={e:sum(1<<i for i,row in enumerate(triangles) if e in row) for e in available}
            @cache
            def optimum(unhit):
                if not unhit:
                    return 0
                pivot=(unhit & -unhit).bit_length()-1
                return 1+min(optimum(unhit & ~incidence[e]) for e in triangles[pivot])
            opt=optimum((1<<len(triangles))-1)
            layer_sizes=[mask.bit_count() for mask in graph]
            assert opt<=min(layer_sizes)
            for c in range(3):
                assert sum(incidence[e].bit_count() for e in available if e//size==c)==len(triangles)
            # For equal nominal per-edge load, the finite bound lower-bounds
            # even the *optimal* cover. Minimize error by taking each observed load.
            distinct={incidence[e].bit_count() for e in available} | {1}
            for mu in distinct:
                if mu:
                    excess=sum(max(0,incidence[e].bit_count()-mu) for e in available)
                    assert len(triangles)<=mu*opt+excess
            checked+=1
            positive+=bool(triangles)
            tight+=opt>0 and opt==min(layer_sizes)
    return {'overlay_configurations':checked,'containing_rainbow_triangle':positive,
            'minimum_cover_equals_smallest_layer_nonzero':tight}


if __name__=='__main__':
    print(json.dumps({'variance_checks':variance_checks(),**cover_examples()},indent=2))
