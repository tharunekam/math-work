"""Replay stored reverse walk counts via independent forward graph construction."""
from collections import deque
from pathlib import Path
import json


def enumerate_counts(u, v, length):
    p, q = u*u, v*v
    starts = {(a, -p*a) for a in range(1, 10) if p*a <= q}
    reachable = set(starts); pending = deque(starts)
    incoming = {}; outgoing = {}
    while pending:
        s = pending.popleft(); a, carry = s
        for b in range(10):
            updated = 10*carry + q*abs(a-b) - p*b
            if not -q <= updated <= p:
                continue
            t = (b, updated)
            outgoing.setdefault(s, []).append(t)
            incoming.setdefault(t, []).append(s)
            if t not in reachable:
                reachable.add(t); pending.append(t)
    core = {s for s in reachable if 8*s[1] == p-q}
    pending = deque(core)
    while pending:
        for s in incoming.get(pending.popleft(), []):
            if s not in core:
                core.add(s); pending.append(s)
    states = sorted(core); index = {s:i for i,s in enumerate(states)}
    edges = [(index[s], index[t]) for s in states for t in outgoing.get(s, []) if t in index]
    vector = [1]*len(states)
    for _ in range(length):
        nxt = [0]*len(states)
        for source, dest in edges:
            nxt[dest] += vector[source]
        vector = nxt
    return len(states), len(edges), max(vector)


def main():
    stored = json.loads(Path(__file__).with_name('bounds.json').read_text())
    depth = stored['depth']; denominator = stored['denominator']
    for row in stored['lines']:
        u, v = map(int, row['ratio'].split('/'))
        expected = row['states'], row['edges'], int(row['max_reverse_walks'])
        assert enumerate_counts(u, v, depth) == expected
        b = row['upper_numerator']; n = expected[2]*denominator**depth
        assert (b-1)**depth < n <= b**depth
    print(f"Forward transition replay matches all {len(stored['lines'])} graphs and all {depth}-step walk maxima.")

if __name__ == '__main__':
    main()
