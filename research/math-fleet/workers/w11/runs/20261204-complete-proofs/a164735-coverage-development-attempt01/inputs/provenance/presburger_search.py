"""Research model for the unproved Kaprekar three-cycle coverage theorem.

The model uses unbounded integer digit counts and an exact interval-overlap
formula for sorted column pairs.  A solver result is not a Lean proof.  The
missing formal bridge and any solver certificate must be checked separately.
No finite digit-width cut-off is used.
"""

from pathlib import Path
import argparse
import hashlib
import json
import sys
import time

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "kaprekar-classification-deps"))
import z3


def correction(outer, inner, digit):
    return (z3.If(digit == 10 - outer, 1, 0)
            - z3.If(digit == 9 - outer, 1, 0)
            + z3.If(digit == inner - 1, 1, 0)
            - z3.If(digit == inner, 1, 0))


def templates():
    def corr(outer, inner, digit):
        return (int(digit == 10 - outer) - int(digit == 9 - outer)
                + int(digit == inner - 1) - int(digit == inner))
    return sorted({tuple(corr(h, l, i) - corr(h, l, 9 - i)
                         for i in range(1, 5))
                   for h in range(1, 10) for l in range(1, h + 1)})


def minimum(a, b):
    return z3.If(a <= b, a, b)


def maximum(a, b):
    return z3.If(a >= b, a, b)


def add_step(solver, source, target, tag):
    n = z3.Sum(source)
    prefix = [z3.IntVal(0)]
    for h in source:
        prefix.append(prefix[-1] + h)
    # Positions occupied by digit i in the ascending word are [P_i,P_{i+1});
    # positions occupied by digit j in its reverse are [n-P_{j+1},n-P_j).
    overlaps = {}
    for i in range(10):
        for j in range(i + 1, 10):
            value = z3.Int(f"overlap_{tag}_{i}_{j}")
            length = (minimum(prefix[i + 1], n - prefix[j])
                      - maximum(prefix[i], n - prefix[j + 1]))
            solver.add(value == maximum(0, length))
            overlaps[i, j] = value
    gaps = [z3.IntVal(0)] + [z3.Int(f"gap_{tag}_{d}") for d in range(1, 10)]
    for d in range(1, 10):
        solver.add(gaps[d] == z3.Sum([overlaps[i, i + d] for i in range(10 - d)]))
    pairs = z3.Sum(gaps)
    center = n - 2 * pairs
    outer, inner = z3.Ints(f"outer_{tag} inner_{tag}")
    solver.add(1 <= inner, inner <= outer, outer <= 9, center >= 0)
    solver.add(z3.Or([z3.And(outer == d, gaps[d] > 0) for d in range(1, 10)]))
    solver.add(z3.Or([z3.And(inner == d, gaps[d] > 0) for d in range(1, 10)]))
    for d in range(1, 10):
        solver.add(z3.Implies(gaps[d] > 0, z3.And(inner <= d, d <= outer)))
    # With one strict pair, the most significant result digit is outer-1;
    # with at least two, it is outer. This excludes a lost leading zero.
    solver.add(z3.Or(pairs >= 2, outer >= 2))
    for digit in range(10):
        solver.add(target[digit] == gaps[digit] + gaps[9 - digit]
                   + (center if digit == 9 else 0) + correction(outer, inner, digit))
    return {"outer": outer, "inner": inner, "center": center, "gaps": gaps}


def add_step_chain(solver, source, target, tag):
    """Equivalent sorted-pair model using a noncrossing support matrix.

    Any populated pairs (i,j), (k,l) with i<k must have j>=l. Thus the
    populated support can be read with ascending low digits and descending
    high digits. Its central constant digit lies between every pair.
    """
    pairs = {(i, j): z3.Int(f"pair_{tag}_{i}_{j}")
             for i in range(10) for j in range(i + 1, 10)}
    center, center_digit = z3.Ints(f"center_{tag} center_digit_{tag}")
    solver.add(*[p >= 0 for p in pairs.values()])
    solver.add(center >= 0, center_digit >= 0, center_digit <= 9)
    for (i, j), amount in pairs.items():
        solver.add(z3.Implies(z3.And(amount > 0, center > 0),
                             z3.And(i <= center_digit, center_digit <= j)))
        for (k, ell), other in pairs.items():
            if i < k and j < ell:
                solver.add(z3.Or(amount == 0, other == 0))
    for digit in range(10):
        solver.add(source[digit] ==
                   z3.Sum([amount for (i, j), amount in pairs.items() if digit in (i, j)])
                   + z3.If(center_digit == digit, center, 0))
    gaps = [z3.IntVal(0)] + [z3.Int(f"gap_{tag}_{d}") for d in range(1, 10)]
    for d in range(1, 10):
        solver.add(gaps[d] == z3.Sum([pairs[i, i + d] for i in range(10 - d)]))
    pair_count = z3.Sum(gaps)
    outer, inner = z3.Ints(f"outer_{tag} inner_{tag}")
    solver.add(1 <= inner, inner <= outer, outer <= 9)
    solver.add(z3.Or([z3.And(outer == d, gaps[d] > 0) for d in range(1, 10)]))
    solver.add(z3.Or([z3.And(inner == d, gaps[d] > 0) for d in range(1, 10)]))
    for d in range(1, 10):
        solver.add(z3.Implies(gaps[d] > 0, z3.And(inner <= d, d <= outer)))
    solver.add(z3.Or(pair_count >= 2, outer >= 2))
    for digit in range(10):
        solver.add(target[digit] == gaps[digit] + gaps[9 - digit]
                   + (center if digit == 9 else 0) + correction(outer, inner, digit))
    return {"outer": outer, "inner": inner, "center": center, "gaps": gaps}


def known_family(h):
    a = z3.And(h[0] == 1, h[2] == 0, h[7] == 0, h[9] == 0,
               h[3] >= 1, h[4] >= 2, h[5] == h[4] - 1,
               h[6] == h[3] + 1, h[8] == h[1] + 1)
    b = z3.And(h[0] == 1, h[4] == 0, h[5] == 0, h[9] == 0,
               h[2] >= 2, h[3] >= 1, h[6] == h[3],
               h[7] == h[2] - 1, h[8] == h[1] + 2)
    c = z3.And(h[0] == 0, h[1] == 0, h[8] == 1, h[9] == 0,
               h[2] >= 2, h[3] >= 1, h[4] >= 1,
               h[5] == h[4], h[6] == h[3] + 1, h[7] == h[2] - 2)
    return z3.Or(a, b, c)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--timeout-ms", type=int, default=55000)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--signature", type=int)
    parser.add_argument("--derived-bounds", action="store_true")
    parser.add_argument("--encoding", choices=["overlap", "chain"], default="overlap")
    parser.add_argument("--bare-cycle", action="store_true")
    parser.add_argument("--output", default="attempt-01")
    args = parser.parse_args()
    solver = z3.SolverFor("QF_LIA")
    solver.set(timeout=args.timeout_ms, random_seed=args.seed)
    hist = [[z3.Int(f"h{phase}_{digit}") for digit in range(10)] for phase in range(3)]
    signatures = templates()
    assert len(signatures) == 21
    for h in hist:
        solver.add(*[v >= 0 for v in h])
        solver.add(z3.Sum(h) == z3.Sum(hist[0]))
        if not args.bare_cycle:
            solver.add(h[9] - h[0] >= -2)
        if args.derived_bounds:
            # Independently derived from the endpoint formula: zero-count
            # height max(1,h0) cannot increase. A periodic value >=2 forces
            # H=9,L=1 on every edge and hence balanced signatures throughout.
            solver.add(h[0] <= 1, h[9] - h[0] >= -1)
        if not args.bare_cycle:
            solver.add(z3.Or([z3.And([h[i] - h[9 - i] == sig[i - 1]
                                      for i in range(1, 5)]) for sig in signatures]))
    step_builder = add_step_chain if args.encoding == "chain" else add_step
    steps = [step_builder(solver, hist[p], hist[(p + 1) % 3], str(p)) for p in range(3)]
    for p in range(3):
        solver.add(z3.Or([hist[p][d] != hist[(p + 1) % 3][d] for d in range(10)]))
    solver.add(z3.Or([hist[0][d] != hist[0][9 - d] for d in range(1, 5)]))
    solver.add(z3.Not(known_family(hist[0])))
    if args.signature is not None:
        sig = signatures[args.signature]
        solver.add(*[hist[0][d] - hist[0][9 - d] == sig[d - 1] for d in range(1, 5)])
    else:
        sig = None
    query = solver.to_smt2()
    (ROOT / (args.output + ".smt2")).write_text(query)
    start = time.monotonic()
    answer = solver.check()
    report = {
        "problem": "oeis-a164735.R1.H2.R1.H1",
        "research_only": True,
        "official_checked": False,
        "unbounded_digit_counts": True,
        "z3_version": z3.get_version_string(),
        "signature": sig,
        "derived_bounds": args.derived_bounds,
        "encoding": args.encoding,
        "bare_cycle": args.bare_cycle,
        "timeout_ms": args.timeout_ms,
        "seed": args.seed,
        "result": str(answer),
        "elapsed_seconds": round(time.monotonic() - start, 3),
        "query_sha256": hashlib.sha256(query.encode()).hexdigest(),
        "statistics": str(solver.statistics()),
        "limitation": "The arithmetic encoding and any solver certificate have not been formalized in Lean.",
    }
    if answer == z3.sat:
        model = solver.model()
        report["histograms"] = [[model.eval(v).as_long() for v in h] for h in hist]
        report["width"] = sum(report["histograms"][0])
        report["steps"] = [{"outer": model.eval(s["outer"]).as_long(),
                            "inner": model.eval(s["inner"]).as_long(),
                            "center": model.eval(s["center"]).as_long(),
                            "gaps": [model.eval(v).as_long() for v in s["gaps"]]}
                           for s in steps]
    elif answer == z3.unknown:
        report["reason_unknown"] = solver.reason_unknown()
    destination = ROOT / (args.output + ".json")
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2), flush=True)


if __name__ == "__main__":
    main()
