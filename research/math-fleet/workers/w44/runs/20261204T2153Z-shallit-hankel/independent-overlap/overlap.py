"""No positive period d admits w[k+j]=w[k+d+j] at all j in [0,d]."""

from collections import deque
from itertools import product
import json
from pathlib import Path


IMAGES = ((1, 2), (2, 3), (1, 4), (3, 2))
DIGITS = tuple(product(range(2), repeat=2))
STATES = tuple(product((0, -1), (0, -1, -2), (False, True), range(1, 5), range(1, 5)))
INDEX = {s: i for i, s in enumerate(STATES)}


def step(state, k, d):
    a, b, less, x, y = state
    result = 0
    for j, u, v in product(range(2), repeat=3):
        if not less and j > d:
            continue
        na = 2*a+k+j-u
        nb = 2*b+k+d+j-v
        if na not in (0, -1) or nb not in (0, -1, -2):
            continue
        successor = na, nb, less or j < d, IMAGES[x-1][u], IMAGES[y-1][v]
        result |= 1 << INDEX[successor]
    return result


TRANS = [[step(state, *d) for state in STATES] for d in DIGITS]
FINAL = sum(1 << i for i, (a,b,less,x,y) in enumerate(STATES) if a == b == 0 and x != y)


def advance(bits, kd):
    out = 0
    table = TRANS[kd]
    while bits:
        low = bits & -bits
        out |= table[low.bit_length()-1]
        bits ^= low
    return out


def solve():
    # Allow the top two output bits of k+d+j before reading k,d.
    initial = 1 << INDEX[(0,0,False,1,1)]
    initial = advance(advance(initial, 0), 0)
    queue = deque([(initial, False)])
    shallow = {False: [initial], True: []}
    transitions = 0
    while queue:
        state, d_positive = queue.popleft()
        if state not in shallow[d_positive]:
            continue
        if d_positive and not state & FINAL:
            raise AssertionError("Reached a subset forgetting every mismatch")
        for kd, (_, d) in enumerate(DIGITS):
            transitions += 1
            successor = advance(state, kd)
            next_positive = d_positive or bool(d)
            small = shallow[next_positive]
            if any(s & successor == s for s in small):
                continue
            shallow[next_positive] = [s for s in small if s & successor != successor] + [successor]
            queue.append((successor, next_positive))

    # Independently validate the final finite induction: every reachable set contains
    # a listed invariant set of the same d-status; transitions preserve inclusion.
    assert any(s & initial == s for s in shallow[False])
    final_checks = 0
    for p in (False, True):
        for s in shallow[p]:
            assert not p or s & FINAL
            for kd, (_, d) in enumerate(DIGITS):
                t = advance(s, kd)
                assert any(u & t == u for u in shallow[p or bool(d)])
                final_checks += 1
    return {
        "type": "no-overlap-invariant", "base_state_count": len(STATES),
        "construction_transitions": transitions, "final_closure_checks": final_checks,
        "contains_mismatch_when_d_positive": True,
        "minimal_sets": {str(k): [hex(b) for b in v] for k,v in shallow.items()},
    }


if __name__ == "__main__":
    root = Path(__file__).resolve().parent
    result = solve()
    (root / "raw-invariant.json").write_text(json.dumps(result, separators=(",", ":"))+"\n")
    print({k:v for k,v in result.items() if k!="minimal_sets"})
    print("minimal sizes", {k:len(v) for k,v in result["minimal_sets"].items()})
