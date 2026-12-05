"""Exhaust the square-scaled endpoints of H2 slopes with finitely many digit rays."""
from collections import deque
from fractions import Fraction
from math import gcd, isqrt
from ratio_graph import periodic_ratio


def live_graph(r):
    P, Q = r.numerator, r.denominator
    initials = [(a, -P*a) for a in range(1, 10) if P*a <= Q]
    queue = deque(initials)
    discovered = set(initials)
    edges = {}
    pred = {}
    while queue:
        s = queue.popleft()
        last, k = s
        targets = []
        for a in range(10):
            z = 10*k + Q*abs(last-a) - P*a
            if -Q <= z <= P:
                t = (a, z)
                pred.setdefault(t, []).append(s)
                targets.append(t)
                if t not in discovered:
                    discovered.add(t)
                    queue.append(t)
        edges[s] = targets
    degrees = {s: len(t) for s,t in edges.items()}
    dead = deque(s for s in discovered if not degrees[s])
    while dead:
        t = dead.popleft()
        for s in pred.get(t, []):
            degrees[s] -= 1
            if not degrees[s]:
                dead.append(s)
    live = {s: [t for t in out if degrees[t]] for s,out in edges.items() if degrees[s]}
    return initials, live


def endpoint_graph(r):
    initials, live = live_graph(r)
    if not live:
        return 'no-ray', 0, []

    # Enumerate finite histories up to the first repeated state. A reachable cycle
    # with a live exit has infinitely many distinct rays (loop any number of times).
    paths = []
    def dfs(s, stack, positions):
        if s in positions:
            i = positions[s]
            if any(len(live[t]) > 1 for t in stack[i:]):
                return True
            paths.append((tuple(stack[:i+1]), tuple(stack[i+1:]) + (s,)))
            return False
        positions[s] = len(stack)
        stack.append(s)
        for t in live[s]:
            if dfs(t, stack, positions):
                return True
        stack.pop()
        del positions[s]
        return False
    for s in initials:
        if s in live and dfs(s, [], {}):
            return 'infinite-rays', None, []

    admissible = []
    for hist, cycle in paths:
        prefix = ''.join(str(s[0]) for s in hist)
        block = ''.join(str(s[0]) for s in cycle)
        assert periodic_ratio(prefix, block) == r
        x = int(prefix) + Fraction(int(block), 10**len(block)-1)
        for scale in (2, 20):
            z = scale*x
            if isqrt(z.numerator)**2 == z.numerator and isqrt(z.denominator)**2 == z.denominator:
                admissible.append((prefix, block, scale))
    return ('square-endpoint' if admissible else 'no-square-endpoint'), len(paths), admissible


if __name__ == '__main__':
    import argparse, sys
    from collections import Counter
    parser = argparse.ArgumentParser()
    parser.add_argument('cap',type=int)
    args = parser.parse_args()
    sys.setrecursionlimit(200000)
    counts = Counter()
    rays = 0
    peak = (0, None)
    allow = []
    for d in range(2, args.cap+1):
        for n in range(1,d):
            if gcd(n,d)!=1:
                continue
            r=Fraction(n*n,d*d)
            if r>Fraction(33,70):
                counts['above-maximum']+=1
                continue
            kind, finite, good = endpoint_graph(r)
            counts[kind]+=1
            if finite is not None:
                rays += finite
                if finite>peak[0]:
                    peak=(finite, str(Fraction(n,d)))
            if kind=='square-endpoint':
                allow.append((str(Fraction(n,d)),good))
    print('cap:',args.cap)
    print('classification:',dict(sorted(counts.items())))
    print('finite rays checked:',rays)
    print('largest finite ray count:',peak)
    print('rational-square endpoint passes:',allow)
