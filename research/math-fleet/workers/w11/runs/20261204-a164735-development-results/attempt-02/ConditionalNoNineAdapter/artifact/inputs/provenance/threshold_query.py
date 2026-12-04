"""Exact finite arithmetic expansion of the recovered no-nine leaf.

Matches K=max(min(lower tail,upper tail)), E=Nat subtraction, and all three
registered edge equations. It adds no full-width condition or pair-support
assumption. This is a research query, not an accepted Lean proof.
"""
from pathlib import Path
import argparse
import hashlib
import json
import sys
import time

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent.parent / "discrete/a164735-classification"))
from presburger_search import z3, known_family


def minimum(a, b):
    return z3.If(a <= b, a, b)


def maximum(a, b):
    return z3.If(a >= b, a, b)


def threshold_step(solver, source, target, n, phase):
    prefix = [z3.IntVal(0)]
    for x in source:
        prefix.append(prefix[-1]+x)
    K = [z3.Int(f"K{phase}_{d}") for d in range(11)]
    E = [z3.Int(f"E{phase}_{d}") for d in range(10)]
    for d in range(1, 11):
        value = z3.IntVal(0)
        for j in range(10-d):
            value = maximum(value, minimum(prefix[j+1], n-prefix[j+d]))
        solver.add(K[d] == value)
    solver.add(E[0] == 0)
    for d in range(1, 10):
        solver.add(E[d] == maximum(0, K[d]-K[d+1]))
    center = z3.Int(f"center{phase}")
    solver.add(center == maximum(0, n-2*z3.Sum(E)))
    L, H = z3.Ints(f"L{phase} H{phase}")
    # Positive E(L),E(H) and the universal support condition imply these
    # finite bounds, since E(0)=0 and K(d)=0 for every d>=10.
    solver.add(1 <= L, L <= H, H <= 9)
    solver.add(z3.Or([z3.And(L == d, E[d] > 0) for d in range(1, 10)]))
    solver.add(z3.Or([z3.And(H == d, E[d] > 0) for d in range(1, 10)]))
    for d in range(1, 10):
        solver.add(z3.Implies(E[d] > 0, z3.And(L <= d, d <= H)))
    for i in range(10):
        indicator = lambda j: z3.If(j == i, 1, 0)
        correction = indicator(10-H)-indicator(9-H)+indicator(L-1)-indicator(L)
        solver.add(target[i] == E[i]+E[9-i]+(center if i == 9 else 0)+correction)
    return {"K": K, "E": E, "L": L, "H": H, "center": center}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=["no-nine", "classify-eight"], default="no-nine")
    parser.add_argument("--timeout-ms", type=int, default=55000)
    args = parser.parse_args()
    solver = z3.SolverFor("QF_LIA")
    solver.set(timeout=args.timeout_ms, random_seed=164735)
    n = z3.Int("n")
    hs = [[z3.Int(f"h{p}_{i}") for i in range(10)] for p in range(3)]
    solver.add(n >= 0)
    for h in hs:
        solver.add(*[v >= 0 for v in h], z3.Sum(h) == n, h[0] <= 1)
    steps = [threshold_step(solver, hs[p], hs[(p+1)%3], n, p) for p in range(3)]
    solver.add(z3.Or([hs[1][i] != hs[0][i] for i in range(10)]))
    solver.add(z3.Or([hs[0][i] != hs[0][9-i] for i in range(1, 5)]))
    if args.mode == "no-nine":
        solver.add(z3.Or([h[9] > 0 for h in hs]))
    else:
        solver.add(*[h[9] == 0 for h in hs], z3.Not(known_family(hs[0])))
    query = solver.to_smt2()
    path = ROOT / ("exact-" + args.mode)
    path.with_suffix(".smt2").write_text(query)
    start = time.monotonic()
    answer = solver.check()
    report = {"research_only": True, "official_checked": False,
              "target": "oeis-a164735.R1.H2.R1.H1.R1.H" + ("1" if args.mode == "no-nine" else "2"),
              "mode": args.mode, "result": str(answer),
              "seconds": round(time.monotonic()-start, 3), "constraints": len(solver.assertions()),
              "query_bytes": len(query.encode()), "query_sha256": hashlib.sha256(query.encode()).hexdigest(),
              "additional_assumptions": [],
              "derived_finite_bounds": "1<=L<=H<=9 follows from positive E at both endpoints and E(d)=0 for d=0 or d>=10.",
              "limitation": "No Lean kernel proof or official checker receipt is supplied by this search."}
    if answer == z3.sat:
        m = solver.model()
        report["histograms"] = [[m.eval(v).as_long() for v in h] for h in hs]
        report["steps"] = [{"L": m.eval(s["L"]).as_long(), "H": m.eval(s["H"]).as_long(),
                            "E": [m.eval(v).as_long() for v in s["E"]],
                            "center": m.eval(s["center"]).as_long()} for s in steps]
    if answer == z3.unknown:
        report["reason_unknown"] = solver.reason_unknown()
    path.with_suffix(".json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps(report, indent=2), flush=True)


if __name__ == "__main__":
    main()
