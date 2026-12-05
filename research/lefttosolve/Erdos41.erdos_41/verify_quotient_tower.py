"""Exhaust all modular B3 sets in small cyclic groups and check the fiber packing formula."""
from itertools import combinations, combinations_with_replacement
from math import comb


def verify():
    sets_checked = quotients_checked = fibers_checked = 0
    for modulus in range(2, 35):
        size = 1
        while comb(size + 2, 3) <= modulus:
            # Translating one vertex to zero leaves the occupancy inequalities unchanged.
            for rest in combinations(range(1, modulus), size - 1):
                points = (0,) + rest
                sums = {sum(t) % modulus for t in combinations_with_replacement(points, 3)}
                if len(sums) != comb(size + 2, 3):
                    continue
                sets_checked += 1
                for divisor in range(1, modulus):
                    if modulus % divisor:
                        continue
                    kernel = modulus // divisor
                    groups = [[a for a in points if a % divisor == r] for r in range(divisor)]
                    groups = [g for g in groups if g]
                    quotients_checked += 1
                    if len(groups) >= 8:
                        assert 2 * size**3 <= kernel * len(groups)**3
                    for group in groups:
                        values = set(group)
                        same = len(group)*comb(len(group), 2)
                        other = len(group)*sum(len(g)*(len(g)-1) for g in groups if g is not group)
                        for a in group:
                            for c in group:
                                if a != c:
                                    for b in group:
                                        if a <= b and b != c:
                                            values.add((a+b-c) % modulus)
                            for g in groups:
                                if g is not group:
                                    for x in g:
                                        for y in g:
                                            if x != y:
                                                values.add((a+x-y) % modulus)
                        assert len(values) == len(group)+same+other <= kernel
                        fibers_checked += 1
            size += 1
    # Exercise the n >= 8 contraction using fibers in very large cyclic groups.
    # The projected points are powers of four, so their triple sums have no base-four carry.
    for n in (8, 10, 15):
        h = 4**n
        base = [4**i for i in range(n)]
        a = base + [base[0] + h]
        modulus = 4*h
        assert len({sum(t) % modulus for t in combinations_with_replacement(a,3)}) == comb(len(a)+2,3)
        assert 2*len(a)**3 <= 4*len(base)**3
    print(f"{sets_checked} translated cyclic B3 sets, {quotients_checked} quotients, {fibers_checked} fibers")


if __name__ == "__main__":
    verify()
