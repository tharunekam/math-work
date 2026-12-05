"""Greedy allocation for bounded-incidence bag completion, using actual vertices."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations
import json


def allocate(petals, budgets, ordinary_count, initial_degree_bound):
    """The caller removes the chosen hub set before passing petals."""
    owners = [[] for _ in range(ordinary_count)]
    bags = [set(p) for p in petals]
    assert all(bags) and len(bags) == len(budgets)
    for j, bag in enumerate(bags):
        for v in bag:
            owners[v].append(j)
    assert all(len(s) <= initial_degree_bound for s in owners)
    maximum = max(len(p) + b for p, b in zip(bags, budgets))
    ceiling = 2 * maximum * initial_degree_bound
    assert ordinary_count > 2 * maximum**2 * ceiling
    assert len(bags) <= ordinary_count * initial_degree_bound
    saturated = set()
    pointer = 0
    for i, budget in enumerate(budgets):
        for _ in range(budget):
            neighbors = {j for x in bags[i] for j in owners[x]}
            forbidden = {v for j in neighbors for v in bags[j]}
            assert len(forbidden) <= maximum**2 * ceiling
            assert 2 * len(saturated) <= ordinary_count
            while pointer in forbidden or pointer in saturated:
                pointer = (pointer + 1) % ordinary_count
            chosen = pointer
            pointer = (pointer + 1) % ordinary_count
            bags[i].add(chosen)
            owners[chosen].append(i)
            if len(owners[chosen]) == ceiling:
                saturated.add(chosen)
    return bags


def pair_sizes(bags):
    owners = defaultdict(list)
    for j, bag in enumerate(bags):
        for v in bag:
            owners[v].append(j)
    totals = Counter()
    for rows in owners.values():
        totals.update(combinations(rows, 2))
    return totals


def check_ring(group_size, budget):
    # Consecutive bags initially share a whole group, every ordinary vertex
    # already occurs in two bags, and no petal has a private vertex.
    max_size = 2 * group_size + budget
    fixed = 4 * max_size**3 * 2
    count = fixed // group_size + 1
    ground = count * group_size
    petals = [{((i - j) % count) * group_size + a for j in (0, 1)
               for a in range(group_size)} for i in range(count)]
    new = allocate(petals, [budget] * count, ground, 2)
    initial = pair_sizes(petals)
    final = pair_sizes(new)
    assert all(len(s) == max_size and p <= s for p, s in zip(petals, new))
    assert all(v == initial.get(pair, 0) or (initial.get(pair, 0) == 0 and v == 1)
               for pair, v in final.items())
    raw = json.dumps([sorted(s) for s in new], separators=(',', ':')).encode()
    return dict(bags=count, vertices=ground, group_size=group_size, spares=budget,
                initial_largest=max(initial.values()), final_largest=max(final.values()),
                new_single_intersections=len(final)-len(initial), allocation_sha256=sha256(raw).hexdigest())


if __name__ == '__main__':
    print(json.dumps([check_ring(g, p) for g, p in ((2, 1), (2, 3), (3, 2))], indent=2))
