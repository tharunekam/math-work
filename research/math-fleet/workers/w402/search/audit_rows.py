"""Replay every row with a separate, finite-set implementation of the checker."""
import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path


def edge(a, b):
    return frozenset((a, b))


def audit(rows, bound):
    totals = Counter()
    metadata = getattr(rows, "metadata", lambda i: rows[i][:2])
    for idx, (order, edges, pivot, seen, actions) in enumerate(rows):
        assert 2 <= order <= bound and 0 <= pivot < order
        assert all(0 <= a < order and 0 <= b < order and a != b for a, b in edges)
        assert len(seen) < (2 if pivot < 2 else 3)
        graph = {edge(a, b) for a, b in edges}
        for j in range(order + int(order < bound)):
            if j < order and (j == pivot or j in seen):
                continue
            outcome = actions[j]
            assert outcome is not None
            host = graph | {edge(pivot, j)}
            placed = max(order, j + 1)
            if isinstance(outcome, list):
                walk = outcome
                assert len(walk) in (4, 8, 16) and len(set(walk)) == len(walk)
                assert all(0 <= k < placed for k in walk)
                assert all(edge(a, b) in host for a, b in zip(walk, walk[1:] + walk[:1]))
                totals['cycle_' + str(len(walk))] += 1
            else:
                number = outcome if isinstance(outcome, int) else outcome['row']
                assert 0 <= number < idx
                target_order, target_edges = metadata(number)
                if isinstance(outcome, int):
                    assert target_order == placed
                    names = list(range(placed))
                    totals['identity'] += 1
                else:
                    names = outcome['labels']
                    assert len(names) == target_order and names[:2] == [0, 1]
                    assert len(set(names)) == len(names) and all(0 <= v < placed for v in names)
                    totals['embedding'] += 1
                assert all(edge(names[a], names[b]) in host for a, b in target_edges)
    assert rows[-1][0:2] == [2, []]
    return dict(bound=bound, rows=len(rows), witnesses=dict(totals))


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bound',type=int)
    parser.add_argument('file',type=Path)
    args=parser.parse_args()
    data=args.file.read_bytes()
    print(json.dumps({**audit(json.loads(data),args.bound),'sha256':hashlib.sha256(data).hexdigest()}))
