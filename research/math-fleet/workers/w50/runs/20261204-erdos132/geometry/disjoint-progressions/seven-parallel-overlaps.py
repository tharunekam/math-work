"""Bound the simultaneous supports of the remaining parallel six-spoke words.

Run seven-parallel-words.js and seven-parallel-components.py first.
The position numerators P,T share the same nonvanishing metric denominator
on every specialist fiber. Equalities of their residues along an irreducible
curve therefore persist on its whole allowed locus.
"""
from pathlib import Path
import json
import sympy as sp

d, H = sp.symbols("d H")
raw = json.loads(Path("q7-parallel-components.json").read_text())
graphs = []
for eq, row in raw.items():
    locations = set(row["universal"])
    for positions in row["sites"].values():
        locations.update(positions)
    if not locations:
        continue
    equation = sp.Poly(sp.sympify(eq), H)
    assert equation.degree() == 1 and equation.LC().is_Rational
    graphs.append((sp.cancel(-equation.TC()/equation.LC()),len(locations)))

# Distinct polynomial graphs meet only above zeros of pairwise differences.
atoms = set()
for j, (a, _) in enumerate(graphs):
    for b, _ in graphs[:j]:
        p = sp.Poly(a-b, d, domain=sp.QQ)
        assert not p.is_zero
        for f, _ in p.factor_list()[1]:
            atoms.add(f.monic())
rows = []
for f in sorted(atoms, key=str):
    cap = {}
    for a, count in graphs:
        h = str(sp.Poly(a, d, domain=sp.QQ).rem(f).as_expr())
        cap[h] = cap.get(h,0) + count
    rows.append({"polynomial":str(f.as_expr()), "cap":max(cap.values())})
generic = max(count for _, count in graphs)
print(json.dumps({"graphs":len(graphs), "generic":generic, "atoms":rows,
                  "max":max([generic]+[r["cap"] for r in rows])},sort_keys=True))
