"""Budget-only exhaustive reduction; no SAT search or geometry is assumed here.

The input domain uses the separately sourced corner >=2, adjacent-pair >=5,
and corner-total >=12 results. Coarse covers are deliberately weaker than
the disjoint classification; omitted lower bounds cannot lose a packing.
"""
from collections import Counter
import hashlib
from itertools import product
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
import signed_model as model

ROOT = Path(__file__).resolve().parent
POINTS = ((-1, -1), (-1, 1), (1, -1), (1, 1))


def transforms(v):
    for row_sign, col_sign, transpose in product((1, -1), (1, -1), (False, True)):
        moved = {}
        for (r, c), value in zip(POINTS, v[:4]):
            t = (col_sign*c, row_sign*r) if transpose else (row_sign*r, col_sign*c)
            moved[t] = value
        yield tuple(moved[p] for p in POINTS) + (v[4],), dict(
            row_sign=row_sign, col_sign=col_sign, transpose=transpose)


def family(v):
    q = v[:4]
    twos = [i for i, n in enumerate(q) if n == 2]
    if len(twos) == 2:
        assert twos[0] ^ twos[1] == 3
        return "A_two_opposite_twos"
    if not twos:
        return "E_no_twos"
    assert len(twos) == 1
    i = twos[0]
    if any(q[i ^ j] == 3 for j in (1, 2)):
        return "B_one_two_adjacent_three"
    if q[i ^ 3] == 3:
        return "C_one_two_opposite_three"
    return "D_one_two_no_threes"


def orientation_ok(name, v):
    nw, ne, sw, se, x = v
    if name.startswith("A_"):
        return nw == se == 2 and ne <= sw and ne+sw+x == 11
    if name.startswith("B_"):
        return nw == 2 and ne == 3 and sw+se+x == 10
    if name.startswith("C_"):
        return nw == 2 and se == 3 and 4 <= ne <= sw and ne+sw+x == 10
    if name.startswith("D_"):
        return nw == 2 and min(ne, sw, se) >= 4 and ne <= sw and ne+sw+se+x == 13
    return nw == 3 and min(ne, sw, se) >= 3 and ne+sw+se+x == 12


def main():
    directed, representatives = model.budgets()
    families = {}
    for name in sorted(set(map(family, directed))):
        members = [v for v in directed if family(v) == name]
        reps = [v for v in representatives if family(v) == name]
        families[name] = dict(directed_count=len(members), orbit_count=len(reps),
                             by_cross_holes=dict(sorted(Counter(v[-1] for v in members).items())),
                             representatives=reps)
    witnesses = []
    for v in directed:
        name = family(v)
        choices = [(w, t) for w, t in transforms(v) if orientation_ok(name, w)]
        assert choices
        w, t = min(choices, key=lambda z: z[0])
        witnesses.append(dict(budget=v, family=name, oriented_budget=w, transform=t))
    assert sum(f["directed_count"] for f in families.values()) == 207
    assert sum(f["orbit_count"] for f in families.values()) == 40
    a_subfamilies = {
        str(k): [v for v in families["A_two_opposite_twos"]["representatives"] if v[1] == k]
        for k in (3, 4, 5)
    }
    assert [len(a_subfamilies[str(k)]) for k in (3, 4, 5)] == [4, 4, 2]
    data = dict(
        scope="Exhaustive integer-budget classification; not a packing existence result or UNSAT certificate.",
        coordinate_order=["NW", "NE", "SW", "SE", "cross"],
        assumptions=["each corner >=2", "each adjacent pair >=5", "corner sum >=12", "total holes =15"],
        directed_count=207, orbit_count=40, families=families,
        two_opposite_twos_subfamilies=a_subfamilies,
        orientation_witnesses=witnesses,
        source_code_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    target = ROOT / "coarse-families.json"
    target.write_text(json.dumps(data, indent=2) + "\n")
    print(json.dumps({k: {t: v[t] for t in ("directed_count", "orbit_count", "by_cross_holes")}
                      for k, v in families.items()}, indent=2))
    print("Saved", target)


if __name__ == "__main__":
    main()
