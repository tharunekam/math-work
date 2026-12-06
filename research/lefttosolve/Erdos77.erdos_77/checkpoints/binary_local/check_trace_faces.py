"""Check the maximum-clique trace decomposition in every labelled graph up to order six."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json


def subsets(mask):
    sub = mask
    while True:
        yield sub
        if sub == 0:
            return
        sub = (sub - 1) & mask


def check():
    digest = sha256()
    totals = Counter()
    for n in range(1, 7):
        full = (1 << n) - 1
        edges = list(combinations(range(n), 2))
        for coloring in range(1 << len(edges)):
            adjacent = [0] * n
            for bit, (i, j) in enumerate(edges):
                if coloring >> bit & 1:
                    adjacent[i] |= 1 << j
                    adjacent[j] |= 1 << i
            cliques = [0] * (1 << n)
            for part in range(1, 1 << n):
                x = (part & -part).bit_length() - 1
                rest = part ^ (1 << x)
                insert = (1 << x) | cliques[rest & adjacent[x]]
                cliques[part] = max((insert, cliques[rest]), key=int.bit_count)
            totals['labelled_graphs'] += 1
            for v in range(n):
                S = adjacent[v]
                I = cliques[S]
                outside = S ^ I
                traces = {x: I & ~adjacent[x] for x in range(n) if outside >> x & 1}
                for t in range(I.bit_count() + 1):
                    low = {x for x, trace in traces.items() if trace.bit_count() <= t}
                    high = set(traces) - low
                    covered = 0
                    face_total = 0
                    for T in subsets(I):
                        if T.bit_count() != t:
                            continue
                        face = sum(1 << x for x, trace in traces.items() if trace & ~T == 0)
                        assert cliques[face].bit_count() <= t
                        face_total += face.bit_count()
                        covered |= face
                    assert covered == sum(1 << x for x in low)
                    assert len(low) <= face_total
                    incidence = sum(trace.bit_count() for trace in traces.values())
                    columns = sum(sum(not (adjacent[i] >> x & 1) for x in traces)
                                  for i in range(n) if I >> i & 1)
                    assert incidence == columns and (t + 1) * len(high) <= columns
                    assert S.bit_count() == I.bit_count() + len(low) + len(high)
                    digest.update(bytes([n, v, I, t, len(low), len(high), face_total, columns]))
                    totals['trace_width_certificates'] += 1
    return dict(totals, ordered_trace_sha256=digest.hexdigest())


if __name__ == '__main__':
    print(json.dumps(check(), indent=2))
