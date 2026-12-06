"""Check translated Hall obstructions using only the Python standard library."""
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
import json

def check(certificate):
    rows = certificate["anchors"]
    assert len(set(d for d, _ in rows)) == len(rows)
    lower_edge = max(a-d for d, a in rows)
    upper_edge = min(a+3*d for d, a in rows)
    levels = [set(a+j*d for d, a in rows) for j in range(3)]
    assert all(lower_edge < min(level) <= max(level) < upper_edge for level in levels)
    assert sum(map(len, levels)) < len(rows)
    for (d, a), (e, b) in combinations(rows, 2):
        assert (a-b) % gcd(d, e) == 0
    # For q dividing d-e, simultaneous translated moduli cannot both
    # be divisible by q unless the two anchor residues agree modulo q.
    max_difference = max(d for d, _ in rows) - min(d for d, _ in rows)
    bad = {}
    for q in range(2, max_difference+1):
        excluded = {(-d) % q for (d, a), (e, b) in combinations(rows, 2)
                    if (d-e) % q == 0 and (a-b) % q != 0}
        if excluded:
            bad[q] = excluded
    step = 70
    restrictions = []
    for q, excluded in bad.items():
        period = q // gcd(q, step)
        residues = [r for r in range(period) if (step*r) % q in excluded]
        if residues:
            restrictions.append((period, residues))
    period = lcm(*(m for m, _ in restrictions))
    allowed = bytearray([1]) * period
    for m, residues in restrictions:
        for r in residues:
            allowed[r::m] = bytes((period-1-r)//m+1)
    assert allowed[0]
    previous = 0
    max_gap = 0
    for t in range(1, period+1):
        if allowed[t % period]:
            max_gap = max(max_gap, t-previous)
            previous = t
    max_row = max(d for d, _ in rows)
    base_lower = upper_edge-lower_edge+1
    constant = 4*max_row-base_lower + 4*(step*max_gap-1)
    return dict(base_n=max_row, lower_edge=lower_edge, upper_edge=upper_edge,
                level_counts=list(map(len, levels)), period_in_steps=period,
                allowed_per_period=sum(allowed), maximum_circular_gap=max_gap,
                step=step, uniform_constant=constant)

if __name__ == "__main__":
    cert = json.loads(Path(__file__).with_name("three-layer-400.json").read_text())
    result = check(cert)
    assert (result["period_in_steps"], result["allowed_per_period"],
            result["maximum_circular_gap"], result["uniform_constant"]) == (8498776, 586872, 130, 36499)
    print(json.dumps(result, indent=2))
