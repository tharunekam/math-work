"""Verify the 25-label finite affine-plane coloring that survives the local bounds."""
from collections import Counter
from itertools import combinations, product

POINTS = list(product(range(5), repeat=2))
DIRECTIONS = (0, 1, 5)  # 5 denotes vertical


def red(a, b):
    x, y = ((u-v) % 5 for u, v in zip(a, b))
    direction = y*pow(x, -1, 5) % 5 if x else 5
    return direction in DIRECTIONS


def main():
    assert all(sum(red(v,w) for w in POINTS if w != v)==12 for v in POINTS)
    counts = Counter()
    five = set()
    for a,b in combinations(POINTS,2):
        color = red(a,b)
        common = {w for w in POINTS if w not in (a,b) and red(a,w)==red(b,w)==color}
        parts=[]
        while common:
            v=min(common)
            part={v}|{w for w in common if w!=v and red(v,w)==color}
            assert all(red(x,y)==color for x,y in combinations(part,2))
            assert all(red(x,y)!=color for x in part for y in common-part)
            common-=part
            parts.append(len(part))
            if len(part)==3:
                five.add(frozenset({a,b}|part))
        counts[tuple(sorted(parts))]+=1
    lines={frozenset((x,(m*x+c)%5) for x in range(5)) for m,c in POINTS}
    lines.update(frozenset((c,y) for y in range(5)) for c in range(5))
    assert counts=={(1,1,3):300} and five==lines and len(five)==30
    assert all(sum(red(a,b) for a,b in combinations(line,2)) in (0,10) for line in five)
    print("edge type histogram",sorted(counts.items()))
    print("all maximal monochromatic five-cliques",len(five))
    print("red/blue degrees",12,12)


if __name__=='__main__':
    main()
