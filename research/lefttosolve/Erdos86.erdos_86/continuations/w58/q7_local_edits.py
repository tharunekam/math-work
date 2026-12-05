"""List exact two- and three-edge exchanges about the released Q7 extremal graphs."""
from collections import Counter
from q7_star_neighbors import star_neighbors
from itertools import combinations, product
from functools import reduce
from pathlib import Path
import json


def bits(mask):
    while mask:
        a = mask & -mask
        yield a
        mask ^= a


def edge(v,i):
    return 1 << (64*i + (v & ((1<<i)-1)) + ((v>>(i+1))<<i))


FACES = tuple(edge(x,i) | edge(x,j) | edge(x^(1<<i),j) | edge(x^(1<<j),i)
              for i,j in combinations(range(7),2) for x in range(128)
              if not x & ((1<<i) | (1<<j)))


def exchanges(g, limit):
    all_edges = (1<<448)-1
    blocks = {e: [] for e in bits(all_edges ^ g)}
    partners = {e: 0 for e in bits(g)}
    for face in FACES:
        holes = face & ~g
        assert holes
        if holes.bit_count()==1:
            fixed = face & g
            blocks[holes].append(fixed)
            for side in bits(fixed):
                partners[side] |= holes
    assert all(sum(q.bit_count() for q in qs) == reduce(int.__or__,qs,0).bit_count() for qs in blocks.values())
    low = {e: data for e,data in blocks.items() if len(data)<=limit}
    assert all(len(blocks[e]) >= 2 for e in blocks)
    low_mask = sum(low)
    valid = set()
    for pivot, obstacles in low.items():
        for chosen in product(*(bits(obstacle) for obstacle in obstacles)):
            base = sum(chosen)
            remaining = limit-len(chosen)
            choices = combinations(bits(g ^ base),remaining) if remaining else ((),)
            for extra in choices:
                remove = base | sum(extra)
                possible = 0
                for side in (*chosen,*extra):
                    possible |= partners[side]
                # Enumerate each set of additions with its smallest edge as pivot.
                possible &= low_mask & - (2*pivot)
                if possible.bit_count() < limit-1:
                    continue
                ready = [e for e in bits(possible) if all(remove & b for b in low[e])]
                for rest in combinations(ready, limit-1):
                    add = pivot | sum(rest)
                    target = (g ^ remove) | add
                    if all(target & f != f for f in FACES):
                        valid.add(target)
    return valid


def main():
    path=Path(__file__).with_name("q7_orbit_masks.json")
    seeds=[int(f"{int(s,16):0448b}"[::-1],2) for s in json.loads(path.read_text())["canonical"]]
    for r in (2,3):
        distribution=Counter()
        empty=0
        first=None
        for index,g in enumerate(seeds):
            out=exchanges(g,r)
            assert all((g^h).bit_count()==2*r and h.bit_count()==304 for h in out)
            if r==3:
                assert out == set(star_neighbors(g))
            distribution[len(out)]+=1
            empty+=sum(any(not h&f for f in FACES) for h in out)
            if out and first is None:
                first=(index,f"{(g^min(out)):0112x}")
        print(f"{r} deletions and additions: neighbors per seed {sorted(distribution.items())}, empty-face outputs {empty}")
        if first: print("first seed and XOR difference in least-significant-edge encoding",*first)


if __name__=="__main__":
    main()
