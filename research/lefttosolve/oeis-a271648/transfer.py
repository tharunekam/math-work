"""Count hosts containing the repeated 21 pattern with three surplus points.

The transfer graph starts at the empty prefix and determinizes the choices of
surplus rows and columns. An event identifies the partners of the newly
exposed row and column in the two ordered lists of earlier unmatched endpoints.
"""
from collections import Counter, deque
from functools import cache
from itertools import product

WHITE = 10
START = (0, 0, (), ())


@cache
def events(size):
    """None joins the two new endpoints. A -1 leaves that endpoint unmatched."""
    return [None] + list(product(range(-1, size), repeat=2))


def advance(required):
    return tuple(k if k == WHITE else k - 1 for k in required)


@cache
def colored_next(new_parity, state):
    used_rows, used_cols, rows, cols = state
    size = len(rows)
    rows, cols = advance(rows), advance(cols)
    result = [set() for _ in events(size)]
    for white_row, white_col in product((False, True), repeat=2):
        nr, nc = used_rows + white_row, used_cols + white_col
        if nr > 3 or nc > 3:
            continue
        row_rank = WHITE if white_row else -used_rows
        col_rank = WHITE if white_col else -used_cols
        row_wants = WHITE if white_row else row_rank + (1 if (new_parity-used_rows) % 2 else -1)
        col_wants = WHITE if white_col else col_rank + (1 if (new_parity-used_cols) % 2 else -1)
        for e, event in enumerate(events(size)):
            if event is None:
                if row_wants != col_rank:
                    continue
                next_rows, next_cols = rows, cols
            else:
                # i chooses the earlier row matched to the new column.
                # j chooses the earlier column matched to the new row.
                i, j = event
                if i >= 0 and rows[i] != col_rank:
                    continue
                if j >= 0 and cols[j] != row_rank:
                    continue
                next_rows = rows if i < 0 else rows[:i] + rows[i+1:]
                next_cols = cols if j < 0 else cols[:j] + cols[j+1:]
                if j < 0:
                    next_rows += (row_wants,)
                if i < 0:
                    next_cols += (col_wants,)
            if len(next_rows) > 4:
                continue
            # An unpaired retained endpoint must require a rank yet to arrive.
            if any(k <= -nc for k in next_rows) or any(k <= -nr for k in next_cols):
                continue
            result[e].add((nr, nc, next_rows, next_cols))
    return tuple(tuple(row) for row in result)


def graph():
    states = [(0, frozenset({START}))]
    ids = {states[0]: 0}
    edges, accepting = [], []
    for parity, possible in states:
        accepting.append((3, 3, (), ()) in possible and parity == 1)
        next_parity = 1 - parity
        size = len(next(iter(possible))[2])
        next_sets = [set() for _ in events(size)]
        for state in possible:
            for dest, extensions in zip(next_sets, colored_next(next_parity, state)):
                dest.update(extensions)
        row = Counter()
        for subset in next_sets:
            if not subset:
                continue
            dest = (next_parity, frozenset(subset))
            if dest not in ids:
                ids[dest] = len(states)
                states.append(dest)
            row[ids[dest]] += 1
        edges.append(tuple(sorted(row.items())))
    return states, edges, accepting


def pull(edges, values):
    return [sum(c * values[j] for j, c in row) for row in edges]


def numerator(n):
    return 32*n**6 + 96*n**5 + 80*n**4 + 16*n**3 + 38*n**2 + 59*n + 39


def main():
    from hashlib import sha256
    from math import comb
    states, edges, accepting = graph()
    print(f"states={len(states)} weighted_arcs={sum(map(len, edges))} accepting={sum(accepting)}")
    encoded = "".join(f"{int(a)} {' '.join(f'{j}/{c}' for j,c in row)}\n" for a, row in zip(accepting, edges))
    print("transfer_sha256=" + sha256(encoded.encode()).hexdigest())
    # v_n(q) counts suffixes of length 2n+3 accepted after DFA state q.
    v = [int(x) for x in accepting]
    for _ in range(3):
        v = pull(edges, v)
    history = deque(maxlen=8)
    for n in range(81):
        if n >= 2:
            assert 3*v[0] == numerator(n), (n, v[0], numerator(n))
        history.append(v)
        print(f"n={n} hosts={v[0]}")
        if len(history) == 8:
            delta_nonzero = sum(
                sum((-1)**(7-j)*comb(7,j)*x for j,x in enumerate(h)) != 0
                for h in zip(*history)
            )
            print(f"seventh_difference_start={n-7} nonzero_states={delta_nonzero}")
            if delta_nonzero == 0:
                return
        v = pull(edges, pull(edges, v))
    raise ValueError("A zero seventh-difference vector was not reached.")


if __name__ == "__main__":
    main()
