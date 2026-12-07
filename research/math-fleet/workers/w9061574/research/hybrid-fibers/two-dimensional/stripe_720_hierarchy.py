"""Verify a hierarchy for one exceptional 720-stripe cell using periodic ordinary divisors."""
from fractions import Fraction
from math import gcd
from pathlib import Path
import json
import sys

from stripe_720_closed import checked_rows
from stripe_720_density import uncovered_area


def image(rows, source):
    k, l, B, C, D = source
    result = []
    for p, e, a, b, c, g in rows:
        aa, bb = a*B, a*C+b*D
        f = gcd(e, gcd(aa, bb))
        t = (c-a*k-b*l) % e
        if t % f == 0:
            n = e//f
            result.append((n, aa//f % n, bb//f % n, t//f))
    return result


def detail(rows, base, source, split, granted, counts):
    k, l, B, C, D = source
    K, L = split
    new_B, new_C, new_D = B*K, C*L % (B*K), D*L
    eligible = [(e, a, b, c) for p, e, a, b, c, g in rows
                if a*new_B % e == 0 and (a*new_C+b*new_D) % e == 0]
    actual = set()
    for u in range(K):
        for v in range(L):
            x, y = k+B*u+C*v, l+D*v
            counts[0] += 1
            if (x,y) in granted:
                actual.add((x,y))
                continue
            if any((a*x+b*y-c) % e == 0 for e, a, b, c in eligible):
                continue
            counts[1] += 1
            assert uncovered_area(image(base, (x, y, new_B, new_C, new_D))) == 0, (x,y)
    assert actual == granted
    return new_B, new_C, new_D


def verify_node(rows, base, node, counts):
    source, split = node["source"], node["split"]
    K, L = split
    _, _, B, C, D = source
    T = (B*K, C*L % (B*K), D*L)
    granted = set()
    for packet in node["packets"]:
        q = packet["q"]
        group = [rows[i] for i in packet["rows"]]
        for p, e, a, b, c, g in group:
            assert a*T[0]*q % e == 0 and (a*T[1]+b*T[2])*q % e == 0
        for x, y in packet["covered"]:
            assert all(any((a*(x+T[0]*u+T[1]*v)+b*(y+T[2]*v)-c) % e == 0
                           for p,e,a,b,c,g in group) for u in range(q) for v in range(q))
            granted.add((x,y))
    for child in node["children"]:
        assert tuple(child["source"][2:]) == T
        verify_node(rows, base, child, counts)
        granted.add(tuple(child["source"][:2]))
    support = base + [rows[i] for i in node.get("extra_support", [])]
    detail(rows, support, source, split, granted, counts)


def audit():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(100_000)
    here = Path(__file__).resolve().parent
    proof = json.loads((here/"stripe-720-hierarchy.json").read_text())
    density = json.loads((here/"stripe-720-density.json").read_text())
    earlier = json.loads((here/"stripe-720-closed-cells.json").read_text())
    base = density["rows"][:]
    for s in earlier["extensions"]:
        if len(base) == proof["baseline_rows"]:
            break
        base.extend(checked_rows(s))
    assert len(base) == proof["baseline_rows"]
    rows = base + proof["extra_rows"]
    m, A = 1, 6
    for p,e,a,b,c,g in rows:
        assert p > 1 and gcd(A,p) == 1 and 0 <= c < e
        assert pow(g,e,p) == 1 and pow(g,a,p) == 2 and pow(g,b,p) == 3
        phase = -pow(g,-c,p) % p
        m += A*((phase-m)*pow(A,-1,p) % p)
        A *= p
    assert str(m) == proof["seed"] and str(A) == proof["modulus"] and m > max(r[0] for r in rows)
    k,l = proof["base_coarse"]
    hulls = json.loads((here/"stripe-720-hulls.json").read_text())
    h = next(z for z in hulls["cases"] if (z["k"],z["l"]) == (k,l))
    B,C,D = h["basis"]
    i,j = h["residue"]
    assert proof["hull_source"] == [k+4320*i,l+4320*j,4320*B,4320*C,4320*D]
    # Reprove the original hull's two membership conditions directly from the 260 base rows.
    old = image(density["rows"], (k,l,4320,0,4320))
    from stripe_720_hulls import normalized
    assert uncovered_area(old + [normalized(D,0,1,j)]) == 0
    assert uncovered_area(old + [normalized(B*D,D,-C,D*i-C*j)]) == 0
    K,L = proof["split"]
    _,_,b,c,d = proof["hull_source"]
    T = (b*K,c*L % (b*K),d*L)
    counts = [0,0]
    granted = set(map(tuple,proof["remaining"]))
    for node in proof["nodes"]:
        assert tuple(node["source"][2:]) == T
        verify_node(rows, base, node, counts)
        granted.add(tuple(node["source"][:2]))
    detail(rows, base, proof["hull_source"], proof["split"], granted, counts)
    # Each coarse class has index 4320*6 in the (k,t) stripe with l=720t.
    # The surviving fine coset has relative index (43200*8640)/(4320**2)*7*35.
    coarse_bad = uncovered_area(image(base, (k,l,4320,0,4320)))
    fine_mass = sum((uncovered_area(image(base, (*z,*T)))
                     for z in proof["remaining"]), Fraction(0))
    fine_index = T[0]*T[2] // 4320**2
    covered_lower_bound = (Fraction(earlier["joint"]) +
                           (coarse_bad-fine_mass/fine_index)/(4320*6))
    assert covered_lower_bound == Fraction(38070831767853113053140347,38070848634813791596800000)
    print("Certified lower bound on the joint ordinary coverage", covered_lower_bound)
    print("Compatible CRT factors",len(rows))
    print("Checked fine cells and baseline exact-count queries", *counts)
    print("Remaining possible cells, representative and common lattice",proof["remaining"],T)


if __name__ == "__main__":
    audit()
