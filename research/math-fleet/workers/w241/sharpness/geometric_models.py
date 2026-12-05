"""Check the H2 geometry of every packed coloring independently of the CNF."""
from itertools import combinations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
POINTS = tuple(range(16))
TRIPLES = list(combinations(POINTS, 3))
FIXED = {(6, 7, 8): True, (7, 8, 9): False, (6, 7, 9): True, (6, 8, 9): True,
         (3, 4, 5): False, (10, 11, 12): True, (7, 9, 10): False}


def check_model(model, omit=None):
    g = {t: bool((model >> i) & 1) for i, t in enumerate(TRIPLES)}
    points = [p for p in POINTS if p != omit]
    fixed = {t: v for t, v in FIXED.items() if omit not in t}
    if any(g[t] != v for t, v in fixed.items()):
        raise ValueError("surviving fixed sign fails")
    for a, b, c, d in combinations(points, 4):
        u, v, w, x = (g[t] for t in [(a,b,c), (a,b,d), (a,c,d), (b,c,d)])
        if not ((u == v == w) or (u == v and w == x) or (v == w == x)):
            raise ValueError("the ordered four-point packet condition fails")
    mono_false5 = None
    for subset in combinations(points, 5):
        signs = {g[t] for t in combinations(subset, 3)}
        if signs == {True}:
            raise ValueError("monochromatic true 5-set")
        if signs == {False}:
            mono_false5 = subset
    for subset in combinations(points, 6):
        if all(not g[t] for t in combinations(subset, 3)):
            raise ValueError("monochromatic false 6-set")
    # Sorted subsets turn the quantified between-point guard into adjacent triples.
    chain = {}
    for n in [3, 4, 5]:
        for subset in combinations(points, n):
            signs = {g[subset[i:i+3]] for i in range(n-2)}
            if len(signs) == 1:
                chain.setdefault((subset[0], subset[-1], n, signs.pop()), subset)
    joined = {}
    for n, m in [(4,4), (5,3)]:
        matches = [(chain[a,b,n,False], chain[a,b,m,True]) for a,b in combinations(points,2)
                   if (a,b,n,False) in chain and (a,b,m,True) in chain]
        joined[str(n) + "+" + str(m)] = matches[0] if matches else None
    return {"omitted_vertex": omit, "surviving_fixed_signs": len(fixed),
            "packet": True, "mono_false5_witness": mono_false5, "no_mono_true5": True,
            "no_mono_false6": True, "joined_witnesses": joined}


if __name__ == "__main__":
    raw = json.loads(Path(sys.argv[1]).read_bytes())
    records = [check_model(int(row["model_bits_lsb_variable_one"], 16), row.get("omitted_vertex"))
               for row in raw["rows"] if row.get("result") == "satisfiable"]
    Path(sys.argv[2]).write_text(json.dumps(records, indent=2) + "\n")
    print("models", len(records), "false5", sum(r["mono_false5_witness"] is not None for r in records),
          "joined44", sum(r["joined_witnesses"]["4+4"] is not None for r in records),
          "joined53", sum(r["joined_witnesses"]["5+3"] is not None for r in records))
