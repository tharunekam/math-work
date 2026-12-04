"""Independent rank-based transfer verifier.

Matches use each endpoint's own relative rank. This file does not import the
demand-based transfer implementation, its graph, or any graph data.
"""
from collections import Counter
from functools import cache
from math import comb

# Relative retained ranks are nonpositive. A positive value marks a surplus.
EXTRA = 1


def required(row_rank, parity, used_rows, used_columns):
    """Opposite retained rank minus the current number of retained columns."""
    parity_of_rank = (parity - used_rows + row_rank) % 2
    adjustment = 1 if parity_of_rank else -1
    return used_columns - used_rows + row_rank + adjustment


@cache
def next_coloring(state, parity, event):
    used_rows, used_columns, old_rows, old_columns = state
    successors = []
    for kind in range(4):
        row_extra = kind % 2
        column_extra = kind // 2
        cr = used_rows + row_extra
        cc = used_columns + column_extra
        if max(cr, cc) > 3:
            continue
        rows = [x if x == EXTRA else x - (1-row_extra) for x in old_rows]
        cols = [x if x == EXTRA else x - (1-column_extra) for x in old_columns]
        newr, newc = (EXTRA if row_extra else 0), (EXTRA if column_extra else 0)

        def match(r, c):
            if r == EXTRA or c == EXTRA:
                return r == c
            return required(r, parity, cr, cc) == c

        if event is None:
            if not match(newr, newc):
                continue
        else:
            # Positive positions address earlier open endpoints; zero leaves open.
            ri, ci = event
            if ri and not match(rows[ri-1], newc):
                continue
            if ci and not match(newr, cols[ci-1]):
                continue
            if ri:
                del rows[ri-1]
            if ci:
                del cols[ci-1]
            if not ci:
                rows.append(newr)
            if not ri:
                cols.append(newc)
        if len(rows) > 4:
            continue
        if any(x != EXTRA and required(x,parity,cr,cc) <= 0 for x in rows):
            continue
        if any(x != EXTRA and required(x,parity,cc,cr) <= 0 for x in cols):
            continue
        successors.append((cr, cc, tuple(rows), tuple(cols)))
    return successors


def make_graph():
    start = (0, frozenset({(0, 0, (), ())}))
    ids = {start: 0}
    queue = [start]
    adj, accept = [], []
    for parity, possibilities in queue:
        k = len(next(iter(possibilities))[2])
        neighbors = Counter()
        for event in [(a,b) for a in reversed(range(k+1)) for b in range(k+1)] + [None]:
            extensions = frozenset(s2 for s in possibilities for s2 in next_coloring(s, 1-parity, event))
            if extensions:
                key = (1-parity, extensions)
                if key not in ids:
                    ids[key] = len(queue)
                    queue.append(key)
                neighbors[ids[key]] += 1
        adj.append(neighbors)
        accept.append(int(parity == 1 and (3,3,(),()) in possibilities))
    return adj, accept


def step(adj, v):
    return [sum(count*v[j] for j,count in arcs.items()) for arcs in adj]


def main():
    adj, v = make_graph()
    print(f"independent states={len(adj)}, arcs={sum(map(len,adj))}, accepting={sum(v)}")
    for _ in range(7):
        v = step(adj,v)
    basis = []
    for k in range(8):
        print(f"basis k={k}, start={v[0]}, min={min(v)}, max={max(v)}, support={sum(x!=0 for x in v)}")
        basis.append(v[0])
        if k == 7:
            assert all(x == 0 for x in v)
        nextv = step(adj,step(adj,v))
        v = [y-x for x,y in zip(v,nextv)]
    assert max(v) == min(v) == 0
    assert basis[-1] == 0
    assert basis[:-1] == [2279,15763,50116,84512,78720,38400,7680]
    for n in range(2,9):
        count = sum(b*comb(n-2,i) for i,b in enumerate(basis) if i<=n-2)
        assert 3*count == 32*n**6+96*n**5+80*n**4+16*n**3+38*n**2+59*n+39


if __name__ == "__main__":
    main()
