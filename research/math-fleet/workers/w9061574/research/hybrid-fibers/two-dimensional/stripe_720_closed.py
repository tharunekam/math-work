"""Verify complete residual cells closed beyond the 260-row period-720 system."""
from fractions import Fraction
from math import gcd
from pathlib import Path
import json

from stripe_720_density import active_rays, uncovered_area


def square_packet(anchor, lattice, packet):
    B, C, D = (lattice[t] for t in ("B", "C", "D"))
    q = packet["q"]
    rows = packet["rows"]
    for p, e, a, b, c, g in rows:
        assert (a*B*q) % e == 0 and ((a*C+b*D)*q) % e == 0
    k, l = anchor
    return all(any((a*(k+B*u+C*v)+b*(l+D*v)) % e == c for p, e, a, b, c, g in rows)
               for u in range(q) for v in range(q))


def checked_rows(stage):
    added = stage["rows"][:]
    claimed = set()
    for packet in stage["packets"]:
        added.extend(packet["rows"])
        for anchor in packet["full"]:
            assert square_packet(anchor, stage["child_lattice"], packet)
            claimed.add(tuple(anchor))
    for child in stage.get("children", []):
        assert tuple(child["target"]) not in claimed
        claimed.add(tuple(child["target"]))
        added.extend(checked_rows(child))
    assert claimed == {tuple(z) for z in stage["remaining"]}
    return added


def audit():
    here = Path(__file__).resolve().parent
    cert = json.loads((here / "stripe-720-closed-cells.json").read_text())
    base = json.loads((here / cert["base"]).read_text())
    rows = base["rows"][:]
    m, A = int(base["seed"]), int(base["modulus"])
    for extension in cert["extensions"]:
        target = extension["target"]
        assert uncovered_area(active_rays(rows, *target)) > 0
        added = checked_rows(extension)
        for p, e, a, b, c, g in added:
            assert p > 1 and gcd(A, p) == 1 and 0 <= c < e
            assert pow(g, e, p) == 1 and pow(g, a, p) == 2 and pow(g, b, p) == 3
            target_residue = -pow(g, -c, p) % p
            m += A*((target_residue-m)*pow(A, -1, p) % p)
            A *= p
        rows += added
        assert m > max(row[0] for row in rows)
        # This rechecks all primary CRT coordinates irrespective of the search's lift choices.
        assert uncovered_area(active_rays(rows, *target)) == 0
    assert str(m) == cert["seed"] and str(A) == cert["modulus"]
    gaps = Fraction(0)
    closed = set()
    for k in [555, 1131, 1419, 1995, 2859, 3435, 4011, 4299]:
        for l in range(0, 4320, 720):
            bad = uncovered_area(active_rays(rows, k, l))
            gaps += bad
            if not bad and uncovered_area(active_rays(base["rows"], k, l)):
                closed.add((k, l))
    assert closed == {tuple(z) for z in cert["formerly_open"]}
    density = 1 - gaps/25920
    assert str(density) == cert["joint"]
    print(len(rows), "distinct compatible factors; newly closed complete coarse cells", sorted(closed))
    print("Covered exponent-pair fraction =", density)


if __name__ == "__main__":
    audit()
