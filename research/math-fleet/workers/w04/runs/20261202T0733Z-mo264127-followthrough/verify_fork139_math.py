"""Replay the integer ODE certificates for the registered MO264127 H1 proof."""

import ast
from collections import Counter
import hashlib
from pathlib import Path
import re
import sys

EXPECTED_SHA256 = "030fcf9aae327e46a98344865d7e9f1573eb6b0e29af94d2f7e7658dcfff94b3"


def read_array(source, name):
    pattern = rf"private def {name}\b[^:]*:.*?:=\s*(!\[.*?\])\s*\n(?:\s*\n)?(?:private|set_option)"
    match = re.search(pattern, source, re.DOTALL)
    assert match is not None, name
    return ast.literal_eval(match[1].replace("![", "["))


def coordinates(d):
    scalar = [(family, m) for family in ("f", "Psi") for m in range(1, d + 1)]
    interior = [("U", m, w) for m in range(1, d - 1) for w in range(d - 1 - m)]
    return scalar + interior


def u_coord(d, m, w):
    # This is the H1 boundary condition for the states reached in the ODE.
    return ("Psi", m) if m + w >= d - 1 or m == d else ("U", m, w)


def derivative(d, state):
    family, m, *width = state
    coeff = Counter()
    coeff[state] -= m
    if family in ("f", "Psi") and m < d:
        rate = (m if family == "f" else d - 1) * (d - m)
        coeff[(family, m + 1)] += rate
        coeff[state] -= rate
    if family == "U":
        w = width[0]
        total = (m + w) * (d - 2) + 2 - m
        r1 = min((m + w) * (d - m), total)
        r0 = total - r1
        coeff[u_coord(d, m + 1, w)] += r1
        coeff[u_coord(d, m, w + 1)] += r0
        coeff[state] -= r1 + r0
    return coeff


def check_degree(source, d):
    states = coordinates(d)
    matrix = read_array(source, f"A{d}")
    rates = read_array(source, f"rates{d}")
    chains = read_array(source, f"rows{d}")
    assert len(matrix) == len(states) and len(chains) == d - 2
    for state, row in zip(states, matrix):
        coeff = derivative(d, state)
        assert [coeff[key] for key in states] == row, (d, state)
    count = 0
    for m, rows in enumerate(chains, 1):
        target = Counter()
        target[("f", m + 1)] -= m
        target[u_coord(d, m + 1, 0)] += m - 1
        target[u_coord(d, m, 1)] += 1
        assert rows[0] == [target[key] for key in states]
        assert len(rows) == len(rates) + 1
        assert all(len(row) == len(states) for row in rows)
        assert not any(rows[-1]) and all(sum(row) >= 0 for row in rows)
        for lam, before, after in zip(rates, rows, rows[1:]):
            for j in range(len(states)):
                assert after[j] == lam * before[j] + sum(
                    value * matrix[i][j] for i, value in enumerate(before)
                )
                count += 1
    print(f"d={d}: {len(states)} states, {len(chains)} target inequalities, {count} coefficient identities verified")


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("fork139-exact.lean")
    proof = path.read_bytes()
    assert hashlib.sha256(proof).hexdigest() == EXPECTED_SHA256
    for degree in (6, 7):
        check_degree(proof.decode(), degree)
