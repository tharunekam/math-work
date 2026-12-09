"""Rebuild the unrestricted-exponent minimum at each rank by integer bit sets."""
import json
from math import isqrt
from pathlib import Path


def primes_below(w):
    return [p for p in range(2, w) if all(p % d for d in range(2, isqrt(p)+1))]


def no_cover(w, k):
    rows = []
    for p in primes_below(w):
        masks = tuple(sum(1 << n for n in range(r or p, w+1, p)) for r in (0,p-1))
        rows.append((p,masks))
    count = 0

    def visit(left, slots, available):
        nonlocal count
        count += 1
        stock = left.bit_count()
        if stock <= slots:
            return False
        if not slots:
            return True
        gains = []
        for p, masks in available:
            hits = tuple((left & m).bit_count() for m in masks)
            if max(hits) > 1:
                gains.append((max(hits),p,hits,masks))
        gains.sort(reverse=True)
        cap = slots + sum(m-1 for m,_,_,_ in gains[:slots])
        if cap < stock:
            return True
        replacing = gains[slots][0] if len(gains)>slots else 1
        forced = [g for g in gains if cap-g[0]+replacing < stock]
        pick = forced[1] if len(forced)>1 else gains[0]
        others = [g for g in gains if g[1] != pick[1]]
        next_rows = [(p,masks) for _,p,_,masks in others]
        cap_with = slots-1 + sum(m-1 for m,_,_,_ in others[:slots-1])
        for hits, mask in zip(pick[2],pick[3]):
            if hits > 1 and cap_with+hits >= stock:
                if not visit(left & ~mask, slots-1, next_rows):
                    return False
        cap_without = slots + sum(m-1 for m,_,_,_ in others[:slots])
        return cap_without < stock or visit(left, slots, next_rows)

    return visit((1 << (w+1))-2, k, rows), count


def main():
    data = json.loads(Path(__file__).with_name("minimum-ranks.json").read_text())
    nodes = 0
    for x in data:
        rank, bound = x["rank"], x["H"]
        labels = set()
        paid = set()
        assert len(x["result"]) == rank
        for p, r in x["result"]:
            if p == 0:
                assert 1 <= r < bound
                paid.add(r)
            else:
                assert p in primes_below(bound) and p not in labels and r in (0,p-1)
                labels.add(p)
                paid.update(range(r or p,bound,p))
        assert paid == set(range(1,bound))
        ok, visited = no_cover(bound,rank)
        assert ok and visited == x["independent_nodes"], (rank,visited,x)
        nodes += visited
    print(f"{len(data)} universal-exponent ranks; {nodes} independently ordered upper states")


if __name__ == "__main__":
    main()
