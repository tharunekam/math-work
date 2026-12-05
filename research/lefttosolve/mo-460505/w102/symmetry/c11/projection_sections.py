"""Exclude eight directions from one cyclic orbit in an external plane."""
from collections import Counter
from itertools import combinations, product

P = 11
LAYER = (1 << P) - 1

def mask(points):
    return sum(1 << x for x in points)

def shift(bits, d):
    a, b = bits & LAYER, bits >> P
    def rotate(x):
        return ((x << d) | (x >> (P-d))) & LAYER
    return rotate(a) | (rotate(b) << P)

def union_projection(bits):
    return (bits & LAYER) | (bits >> P)

def section_shapes(k):
    for n in range(max(0,k-4), min(k,4)+1):
        for a in combinations(range(P), n):
            for b in combinations(set(range(P)) - set(a), k-n):
                shape = mask(a) | (mask(b) << P)
                rotations = [shift(shape,d) for d in range(1,P)]
                if any(x < shape for x in rotations):
                    continue
                shared = {shape & x for x in rotations}
                if all(x.bit_count() <= 3 for x in shared):
                    yield shape, {x for x in shared if x.bit_count() == 3}

def configurations():
    # Up to choosing the origin and generator, the three directions in the
    # unique triple-block orbit are {0,1,3}. This follows by listing all triples
    # whose three undirected differences are distinct.
    projected = (0,1,3)
    signatures = [mask([x+11*s for x,s in zip(projected,signs)])
                  for signs in product(range(2),repeat=3) if len(set(signs))==2]
    yield ()
    for a in signatures:
        yield (a,)
    for a,b in combinations(signatures,2):
        if (a & b).bit_count()<=1:
            yield (a,b)

def surviving(shapes, base):
    lines = {shift(t,d) for t in base for d in range(P)}
    projection = {shift(mask((0,1,3)), d) for d in range(P)}
    for s, triples in shapes:
        if not triples <= lines:
            continue
        if any((s&t).bit_count()==2 for t in lines):
            continue
        projected = union_projection(s)
        n = sum((s&t)==t for t in lines)
        if sum((projected&t)==t for t in projection) != n:
            continue
        k = projected.bit_count()
        if k*(k-1)//2 - 3*n > (13-k)*(k//2):
            continue
        if n > 26 - 6*k + k*(k-1)//2:
            continue
        yield s

def main():
    for k in (7, 8):
        shapes=list(section_shapes(k))
        histogram=Counter()
        for c in configurations():
            count = sum(1 for _ in surviving(shapes,c))
            histogram[(len(c),count)] += 1
        print(f"{k} directions: {len(shapes)} signed sections up to translation; "
              f"(number of line templates, surviving sections) frequencies {sorted(histogram.items())}")
        if k==8:
            assert all(n==0 for _,n in histogram)
    triples = {min(tuple(sorted((u*(x-a))%P for x in t))
                   for u in range(1,P) for a in t) for t in combinations(range(P),3)
               if len({min((x-y)%P,(y-x)%P) for x,y in combinations(t,2)})==3}
    assert triples=={(0,1,3)}

if __name__=='__main__':
    main()
