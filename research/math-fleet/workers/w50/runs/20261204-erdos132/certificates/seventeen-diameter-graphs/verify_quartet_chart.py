"""Exact positive chart for thirteen diameter endpoints at order seventeen."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from verify_fourteen import MONOMIALS, gram_row, one_sign


def factors(gap):
    # The outer gaps have a factor H, the sum of the six middle gaps.
    if gap == 0:
        return [(j, a, c, weight) for j in range(6)
                for a, c, weight in [(1,1,2), (1,0,1)]]
    if gap == 7:
        return [(j, a, c, weight) for j in range(6)
                for a, c, weight in [(1,1,17), (0,1,16)]]
    return [(gap-1,a,c,w) for a,c,w in [(1,1,15),(1,0,16),(0,1,16),(0,0,16)]]


def chart_images():
    result = []
    for monomial in MONOMIALS:
        image = Counter()
        for u,v,w in product(*(factors(x) for x in monomial)):
            middle = tuple(sorted((u[0],v[0],w[0])))
            key = middle + (u[1]+v[1]+w[1], u[2]+v[2]+w[2])
            image[key] += u[3]*v[3]*w[3]
        result.append(tuple(image.items()))
    return result


IMAGES = chart_images()
EDGES = tuple(combinations(range(4),2))
PERMS = [tuple(EDGES.index(tuple(sorted((p[i],p[j])))) for i,j in EDGES)
         for p in permutations(range(4))]


@lru_cache(maxsize=None)
def gram_tests(code):
    row = gram_row(code)
    if one_sign(row):
        return False, False
    image = Counter()
    for value,terms in zip(row,IMAGES):
        if value:
            for key,weight in terms:
                image[key] += value*weight
    return True, not (image and any(image.values()) and
                      (min(image.values()) >= 0 or max(image.values()) <= 0))


@lru_cache(maxsize=None)
def oriented_areas(code):
    n = max(code)
    length = {edge:code[i] for i,edge in enumerate(EDGES)}
    def rank(a,b):
        return length[tuple(sorted((a,b)))]
    def lin(a,b,c):
        return [int(j<a)+int(j<b)-int(j<c) for j in range(n)]
    for start in range(4):
        a,b,c,d = [(start+i)%4 for i in range(4)]
        x,y,z = rank(a,b),rank(a,c),rank(a,d)
        A,B,C = lin(x,x,0),lin(y,y,0),lin(z,z,0)
        U,V,W = lin(x,y,rank(b,c)),lin(x,z,rank(b,d)),lin(y,z,rank(c,d))
        for p,q,r,s in [(A,W,U,V),(U,W,B,V),(U,C,V,W)]:
            if not any(p[i]*q[j]-r[i]*s[j] + (p[j]*q[i]-r[j]*s[i] if j!=i else 0)>0
                       for i in range(n) for j in range(i,n)):
                return False
    diagonals = sorted((code[1],code[4]))
    for pair in [(code[0],code[5]),(code[2],code[3])]:
        if all(x<=y for x,y in zip(diagonals,sorted(pair))):
            return False
    return True


def main():
    from pathlib import Path
    before = after = 0
    table = [0] * 65536
    for code in product(range(1,9),repeat=6):
        used = sorted(set(code))
        pattern = tuple(used.index(x)+1 for x in code)
        if not oriented_areas(pattern):
            continue
        canonical = min(tuple(code[i] for i in perm) for perm in PERMS)
        old,new = gram_tests(canonical)
        before += old
        after += new
        if new:
            index=sum((rank-1) << (3*i) for i,rank in enumerate(code))
            table[index//4] |= 1 << (index%4)
    assert Path(__file__).with_name("thirteen-absolute-quartets.hex").read_text().strip() == "".join(format(v,"x") for v in table)
    from verify import covering_graphs
    import json
    _,graphs,_=covering_graphs(13)
    roots=json.loads(Path(__file__).with_name("thirteen-orbits.json").read_text())
    assert len(roots)==len(graphs)==522 and {tuple(r["w"]) for r in roots}=={tuple(sorted(g)) for g in graphs}
    assert (before,after)==(108388,104057),(before,after)
    print("oriented quartets before/after positive chart",before,after,
          "additionally excluded",before-after)


if __name__ == "__main__":
    main()
