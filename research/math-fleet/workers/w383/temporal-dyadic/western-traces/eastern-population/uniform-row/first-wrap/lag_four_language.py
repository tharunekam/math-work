"""Exact anchored return language at lag four for the Rule 30 two-track section."""
from itertools import product
import json

def advance(a, b):
    next_a = [a[0]] + [a[i] ^ (a[i-1] | b[i-1]) for i in range(1, len(a))]
    next_b = [b[0]] + [b[i] ^ (next_a[i] | b[i-1]) for i in range(1, len(b))]
    return next_a, next_b

def after(bits, ticks):
    a, b = [0] * len(bits), list(bits)
    for _ in range(ticks):
        a, b = advance(a, b)
    return a, b

def label(bits):
    return ''.join(map(str, bits))

def check():
    triples = [label(v) for v in product(range(2), repeat=3)
               if v[0] and not any(after((*v, 0), 4)[0])]
    allowed = [label(v) for v in product(range(2), repeat=4)
               if not after((*v, 0), 4)[0][4]]
    live = set(word[:3] for word in allowed)
    while True:
        update = {word[:3] for word in allowed if word[1:] in live}
        if update == live:
            break
        live = update
    reach = set(triples)
    while True:
        update = reach | {w[1:] for w in allowed if w[:3] in reach and w[1:] in live}
        if update == reach:
            break
        reach = update
    edges = sorted(w for w in allowed if w[:3] in reach and w[1:] in reach and w[1:] in live)
    assert sorted(triples)==['100','101']
    assert edges==['0010','0100','0101','1001','1010']
    for width in (8, 20, 81):
        alt = [int(i % 2 == 0) for i in range(width)]
        a, b = after(alt, 4)
        assert not any(a) and b == [1] + [0] * (width - 1)
    return dict(allowed_bulk_words=allowed, allowed_anchored_prefixes=triples,
                live_reachable_vertices=sorted(reach), live_reachable_words=edges,
                left_phase='100 or 101', one_to_one_distances=[2,3],
                return_image='four ticks from alternating second track give singleton at site zero')

if __name__=='__main__':
    print(json.dumps(check(), indent=2))
