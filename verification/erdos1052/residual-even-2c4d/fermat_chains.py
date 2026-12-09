"""Compute the odd-prime successor closure for the first six Fermat numbers.

For a fixed exceptional prime q, an odd prime on the left of the stripped
Euler identity must occur just once or less unless it equals q. Each prime
factor of the initial component is supported. A supported prime p contributes
all factors of p+1, and every odd divisor there other than q must be supported.
"""
import json
from collections import Counter
from sympy import factorint, isprime

def odd_factors(n):
    factors = {int(p): int(e) for p, e in factorint(n).items()}
    value = 1
    for p, e in factors.items():
        assert isprime(p)
        value *= p**e
    assert value == n
    factors.pop(2, None)
    return factors

def level(t):
    n = 2**(2**t) + 1
    roots = odd_factors(n)
    edges = {}
    todo = list(roots)
    while todo:
        p = todo.pop()
        if p in edges:
            continue
        edges[p] = odd_factors(p + 1)
        todo.extend(edges[p])

    def conflict(q):
        counted = Counter(roots)
        used = set()
        todo = list(roots)
        while todo:
            p = todo.pop()
            if p in used or p == q:
                continue
            used.add(p)
            counted.update(edges[p])
            todo.extend(edges[p])
        return sorted(r for r, e in counted.items() if e >= 2 and r != q)

    # None represents every prime outside the finite closure. For the
    # registered balance, q cannot divide the initial binary component.
    return dict(level=t, initial=n, roots=roots, successors=edges,
                possible_q_in_closure=[q for q in sorted(edges)
                                       if q not in roots and not conflict(q)],
                possible_q_outside_closure=not conflict(None))

if __name__ == "__main__":
    result = [level(t) for t in range(1, 7)]
    assert [(v['possible_q_in_closure'], v['possible_q_outside_closure'])
            for v in result] == [([3], True), ([3], False), ([3, 11, 43], False),
                                  ([3], False), ([], False), ([], False)]
    print(json.dumps(result, indent=2))
