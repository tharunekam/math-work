"""Decide exact rational accumulation ratios of the decimal adjacent-difference map."""
import argparse
from collections import deque
from fractions import Fraction
from math import gcd


def classify(ratio):
    P, Q = ratio.numerator, ratio.denominator
    initial = [(b, -P * b) for b in range(1, 10) if -P * b >= -Q]
    edges = {}
    indegree = {}
    parents = {s: None for s in initial}
    queue = deque(initial)
    while queue:
        b, k = state = queue.popleft()
        targets = []
        for a in range(10):
            new_k = 10 * k + Q * abs(b - a) - P * a
            if -Q <= new_k <= P:
                child = (a, new_k)
                targets.append(child)
                indegree[child] = indegree.get(child, 0) + 1
                if child not in parents:
                    parents[child] = state
                    queue.append(child)
        edges[state] = targets

    # Remove every source in the reachable graph. A nonempty residual contains a cycle.
    sources = deque(s for s in edges if not indegree.get(s))
    removed = set()
    while sources:
        s = sources.popleft()
        removed.add(s)
        for child in edges[s]:
            indegree[child] -= 1
            if not indegree[child]:
                sources.append(child)
    if len(removed) == len(edges):
        return None, len(edges)

    # Backtracking within the finite residual enters a cycle. Then recover its forward word.
    residual = set(edges) - removed
    predecessor = {}
    for s in sorted(residual):
        for child in edges[s]:
            if child in residual:
                predecessor[child] = s
    at = min(residual)
    seen = {}
    trail = []
    while at not in seen:
        seen[at] = len(trail)
        trail.append(at)
        at = predecessor[at]
    cycle = list(reversed(trail[seen[at]:]))
    first = cycle[0]
    assert all(v in edges[u] for u, v in zip(cycle, cycle[1:] + [first]))
    history = [first]
    while parents[history[-1]] is not None:
        history.append(parents[history[-1]])
    prefix = ''.join(str(s[0]) for s in reversed(history))
    block = ''.join(str(s[0]) for s in cycle[1:] + [first])
    assert periodic_ratio(prefix, block) == ratio
    return (prefix, block), len(edges)


def periodic_ratio(prefix, block):
    """Independently evaluate the periodically extended digit word by rational arithmetic."""
    b = int(prefix[-1])
    value = int(prefix)
    base = 10 ** len(block)
    out = 0
    for x, y in zip(prefix, prefix[1:]):
        out = 10 * out + abs(int(x) - int(y))
    edgeblock = 0
    for char in block:
        a = int(char)
        edgeblock = 10 * edgeblock + abs(b - a)
        b = a
    assert b == int(prefix[-1])
    return (out * (base - 1) + edgeblock) / Fraction(value * (base - 1) + int(block))


def verify_global_maximum():
    P, Q = 33, 70
    def weight(b):
        return max(11 * Q * (b + 1) - 10 * P, 11 * Q * (10 - b) - 100 * P)
    for b in range(10):
        assert weight(b) > 0
        if b:
            assert -110 * P * b + weight(b) <= 0
        for a in range(10):
            assert 110 * (Q * abs(b - a) - P * a) + weight(a) <= 10 * weight(b)
    assert Fraction(9, 10) / (1 + Fraction(10, 11)) == Fraction(P, Q)


def census(limit):
    verify_global_maximum()
    count = [0, 0, 0]
    max_states = 0
    witnesses = []
    excluded = []
    for d in range(2, limit + 1):
        for n in range(1, d):
            if gcd(n, d) != 1:
                continue
            r = Fraction(n * n, d * d)
            if r > Fraction(33, 70):
                count[0] += 1
                continue
            witness, states = classify(r)
            max_states = max(max_states, states)
            if witness:
                count[1] += 1
                if d <= 20:
                    witnesses.append((str(Fraction(n, d)), str(r), *witness))
            else:
                count[2] += 1
                if d <= 20:
                    excluded.append(str(Fraction(n, d)))
    print('denominator cap:', limit)
    print('above universal supremum:', count[0])
    print('attained accumulation slopes:', count[1])
    print('rejected by reachable graph:', count[2])
    print('largest reachable graph:', max_states)
    print('attained increment ratios through denominator 20 (ratio, squared, prefix, block):', witnesses)
    print('graph-rejected increment ratios through denominator 20:', excluded)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--census', type=int)
    parser.add_argument('--ratio')
    args = parser.parse_args()
    if args.ratio is not None:
        r = Fraction(args.ratio)
        if r < 0:
            raise ValueError('ratio must be nonnegative')
        print(classify(r))
    if args.census is not None:
        census(args.census)
