"""Check the universal locked four-face relations, allowing arbitrarily named edge components."""
from collections import Counter
from itertools import combinations, product
import json

FACES = ((3,4,5), (1,2,5), (0,2,4), (0,1,3))  # edges ab,ac,ad,bc,bd,cd


def colors(prefix=()):
    if len(prefix) == 6:
        yield prefix
        return
    for value in range(max((0,) + prefix) + 2):
        yield from colors(prefix + (value,))


def record(t):
    parents = list(range(6))

    def root(e):
        while parents[e] != e:
            e = parents[e]
        return e

    records = Counter()
    ordinary = []
    for n,face in enumerate(FACES):
        edges = [(e,(-1)**j*t[e]) for j,e in enumerate(face) if t[e]]
        mult = Counter(abs(x) for e,x in edges)
        if len(edges) == 1 or len(mult) >= 3 or (len(edges) == 2 and len(mult) > 1):
            return None
        if not edges:
            continue
        a = mult.most_common(1)[0][0]
        major = [(e,x) for e,x in edges if abs(x) == a]
        total = sum(x//a for e,x in major)
        sign = (-1)**n
        if len(edges) == 2:
            ordinary.append((major[0][0],major[1][0],bool(total)))
            if total:
                records[f'O{a}'] += sign*total//2
        else:
            if abs(total) != len(major):
                return None
            # These physical nodes must all belong to one balanced cluster.
            for e,_ in major[1:]:
                parents[root(major[0][0])] = root(e)
            others = [x for _,x in edges if abs(x) != a]
            if others:
                x = others[0]
                singleton = x//abs(x)
                records[f'M{abs(x)}_{a}_{singleton*total//2}'] += sign*singleton
            else:
                records[f'P{a}'] += sign*total//3
    if any(bad and root(a) == root(b) for a,b,bad in ordinary):
        return None
    for (a,b,bad),(c,d,bad2) in combinations(ordinary,2):
        if root(a) != root(b) and {root(a),root(b)} == {root(c),root(d)} and (bad or bad2):
            return None
    rel = tuple(sorted((x,y) for x,y in records.items() if y))
    if rel and rel[0][1] < 0:
        rel = tuple((x,-y) for x,y in rel)
    return rel


def run():
    count = Counter()
    relations = set()
    for pattern in colors():
        count['unsigned_patterns'] += 1
        for signs in product((-1,1),repeat=sum(x != 0 for x in pattern)):
            itr = iter(signs)
            t = tuple(x*next(itr) if x else 0 for x in pattern)
            count['signed_patterns'] += 1
            r = record(t)
            if r is not None:
                count['passing_necessary_conditions'] += 1
                if r:
                    relations.add(r)
    return dict(counts=dict(count), nonzero_normalized_relations=sorted(relations))


if __name__ == '__main__':
    print(json.dumps(run(),indent=2))
