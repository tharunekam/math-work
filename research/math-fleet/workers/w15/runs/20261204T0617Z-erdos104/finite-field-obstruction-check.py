"""Exact finite checks for the stated two-line finite-field example (not a real counterexample)."""
from collections import Counter
from itertools import combinations

def check(p):
    squares = {i*i % p for i in range(1,p)}
    points = [(x,y) for x in range(p) for y in (0,2)]
    family = {}
    for a in range(p):
        for b in range(p):
            contact = tuple(q for q in points if ((q[0]-a)**2+(q[1]-b)**2) % p == 1)
            if len(contact) == 4:
                family[a,b] = contact
    character = 1 if (-8) % p in squares else -1
    good, rem = divmod(p-1-2*character, 4)
    assert rem == 0 and len(family) == p*good
    degrees = Counter(q for s in family.values() for q in s)
    pairs = Counter(pair for s in family.values() for pair in combinations(s,2))
    assert all(degrees[q] == 2*good for q in points)
    assert max(pairs.values(),default=0) <= 2
    assert len(set(family.values())) == len(family)
    print(f'p={p}: good heights={good}, four-contact circles={len(family)}, point degree={2*good}')

if __name__ == '__main__':
    for prime in (7,11,19,23,31,43,47,59):
        check(prime)
