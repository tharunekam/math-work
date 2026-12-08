"""Exhaust the finite star-cover inequality for the listed radix rectangles."""
from itertools import combinations
from math import comb

def sidon_subsets(limit, prefix=(), differences=frozenset()):
    yield prefix
    for x in range(prefix[-1]+1 if prefix else 0, limit):
        new = {x-y for y in prefix}
        if new.isdisjoint(differences):
            yield from sidon_subsets(limit, prefix+(x,), differences | new)

def cover_number(edges, rows, columns):
    best = rows+columns
    for picked in range(1 << rows):
        needed = {v for u,v in edges if not (picked >> u) & 1}
        best = min(best, picked.bit_count()+len(needed))
    return best

def matching_number(edges, rows):
    near = [[v for u,v in edges if u == i] for i in range(rows)]
    owner = {}
    def place(i, seen):
        for j in near[i]:
            if j in seen:
                continue
            seen.add(j)
            if j not in owner or place(owner[j], seen):
                owner[j] = i
                return True
        return False
    return sum(place(i, set()) for i in range(rows))

def audit(rows, columns):
    tested = 0
    largest = 0
    minimum = None
    for A in sidon_subsets(rows*columns):
        edges = tuple(divmod(x,columns) for x in A)
        degrees_r = [sum(u == i for u,v in edges) for i in range(rows)]
        degrees_c = [sum(v == i for u,v in edges) for i in range(columns)]
        assert sum(comb(d,2) for d in degrees_r) <= columns-1
        assert sum(comb(d,2) for d in degrees_c) <= rows-1
        tau = cover_number(edges, rows, columns)
        assert tau == matching_number(edges, rows)
        M = len(A)
        margin = tau*(M+2*rows+2*columns-4)-M*M
        assert margin >= 0
        if M >= 2:
            minimum = margin if minimum is None else min(minimum, margin)
        tested += 1
        largest = max(largest, M)
    return dict(rows=rows,columns=columns,sidon_subsets=tested,largest=largest,min_margin_at_least_two=minimum)

if __name__ == "__main__":
    import json
    print(json.dumps([audit(r,c) for r,c in [(2,2),(3,4),(4,4),(4,5),(5,5)]], indent=2))
