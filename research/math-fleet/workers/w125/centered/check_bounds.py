"""Independent integer certificates for prefix growth on nine centered lines."""
from collections import Counter, deque
from math import gcd
import json

RATIOS = [(3, 11), (5, 19), (9, 19), (5, 27), (1, 49), (19, 49),
          (9, 67), (15, 71), (15, 77)]
WEIGHTS = (11, 15, 18, 20, 21, 21, 20, 18, 15, 11)
DEPTH = 1024
SCALE = 10000


def digit_predecessors(a, carry, p, q):
    total = carry + p * a
    if q % 5:
        delta = total * pow(q, -1, 10) % 10
        candidates = {a - delta, a + delta}
    else:
        # Physical previous carries satisfy old + p*b == 0 modulo 5.
        value = total - 25 * a
        if value % 5:
            return []
        candidates = {value // 5 * pow(5 - 2 * p, -1, 10) % 10}
    result = []
    for b in candidates:
        if 0 <= b < 10:
            num = total - q * abs(a - b)
            if num % 10 == 0 and -q <= num // 10 <= p:
                result.append((b, num // 10))
    return sorted(result)


def trimmed_graph(u, v):
    p, q = u*u, v*v
    goal = (p-q)//8
    reverse = {}; forward = {}
    seeds = [(a, goal) for a in range(10)]
    queue = deque(seeds); seen = set(seeds)
    while queue:
        s = queue.popleft()
        reverse[s] = digit_predecessors(*s, p, q)
        for t in reverse[s]:
            forward.setdefault(t, []).append(s)
            if t not in seen:
                seen.add(t); queue.append(t)
    initials = [(a, -p*a) for a in range(1, 10) if (a, -p*a) in seen]
    queue = deque(initials); reachable = set(initials)
    while queue:
        for s in forward.get(queue.popleft(), []):
            if s not in reachable:
                reachable.add(s); queue.append(s)
    states = sorted(reachable); idx = {s: i for i, s in enumerate(states)}
    return [[idx[t] for t in reverse[s] if t in idx] for s in states]


def ceil_root(num, k, lo, hi):
    while lo < hi:
        mid = (lo + hi)//2
        if mid**k >= num:
            hi = mid
        else:
            lo = mid+1
    return lo


def certificate(u, v):
    edges = trimmed_graph(u, v)
    counts = [1]*len(edges)
    for _ in range(DEPTH):
        counts = [sum(counts[i] for i in row) for row in edges]
    max_count = max(counts)
    upper = ceil_root(max_count * SCALE**DEPTH, DEPTH, SCALE, 2*SCALE)
    assert (upper-1)**DEPTH < max_count*SCALE**DEPTH <= upper**DEPTH
    return {'ratio': f'{u}/{v}', 'states': len(edges), 'edges': sum(map(len, edges)),
            'max_reverse_walks': str(max_count), 'upper_numerator': upper}


def main():
    # Finite check of the universal physical-digit bound.
    for b in range(10):
        for d in range(10):
            successors = {a for a in (b-d, b+d) if 0 <= a <= 9}
            assert 21*sum(WEIGHTS[a] for a in successors) <= 41*WEIGHTS[b]
    # Independently exercise the denominator-5 inversion against direct carries,
    # including negative carries and all numerator and denominator residues.
    checks = 0
    for u in range(1, 10, 2):
        if gcd(u, 5) > 1:
            continue
        for v in [5, 15, 25, 35]:
            p, q = u*u, v*v
            for b in range(10):
                for h in [-q//6, -1, 0, 1, p//6]:
                    old = 5*h-p*b
                    if not -q <= old <= p:
                        continue
                    for a in range(10):
                        new = 10*old + q*abs(a-b)-p*a
                        assert digit_predecessors(a, new, p, q) == [(b, old)]
                        checks += 1
    print(json.dumps({'weight': WEIGHTS, 'depth': DEPTH, 'denominator': SCALE,
          'deterministic_transitions_tested': checks,
          'lines': [certificate(u, v) for u, v in RATIOS]}, indent=2))

if __name__ == '__main__':
    main()
