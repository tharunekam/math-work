"""Bounded exploratory search of the 281 branch; never a proof certificate."""
from fractions import Fraction
import json
from pathlib import Path
import time
import sympy
from terminal_cap import cap, terminals

BIG = 2**200
SEED_LOWER = Fraction(BIG, BIG + 1)
SEED_CHARGE = Fraction(BIG + 1, BIG - 1)
MAX_NODES = 400
MAX_DEPTH = 9
records = []
started = time.monotonic()


def visit(D, A, chosen, v):
    if len(records) >= MAX_NODES or time.monotonic() - started > 45:
        return {"status": "unvisited_resource_limit", "chosen": chosen}
    index = len(records)
    record = {"index": index, "chosen": chosen, "D": D, "A": str(A), "v": v}
    records.append(record)
    if A <= 1:
        record.update(status="excluded_abundance")
        return record
    lower = max(chosen[-1] + 1, int(1 / (A - 1)) + 1)
    record["lower"] = lower
    k = int(sum(sympy.factorint(D).values()))
    cutoff = max(10**6, int(1000 * k / (A - 1)))
    if cutoff > 10**16 or len(chosen) >= MAX_DEPTH or k > 12:
        record.update(status="unresolved_size_limit", cutoff=cutoff, tokens=k)
        return record
    # Take a coarse bound first; then discard candidates whose exact terminal
    # cap is already too small for the target ratio at that proposed minimum.
    upper = int((2*k + 5) / (A - 1)) + 2*k + 5
    if upper >= BIG:
        record.update(status="unresolved_seed_scale")
        return record
    candidates = [(r, d) for r, d in terminals(D, upper) if r >= lower]
    for a in range(2, upper.bit_length() + 1):
        r = 2**a - 1
        if lower <= r <= upper and sympy.isprime(r):
            candidates.append((r, 1))
    candidates.sort()
    record["candidate_count"] = len(candidates)
    record["children"] = []
    for r, d in candidates:
        bound, info = cap(D, r, cutoff)
        if bound * SEED_CHARGE < A * SEED_LOWER:
            record["pruned_from"] = r
            record["terminal_cap"] = str(bound)
            record["maximizing_terminal_roots"] = info["finite_best_roots"]
            break
        a = ((r + 1) // d).bit_length() - 1
        child = visit(D // d * r, A * Fraction(r, r + 1), chosen + [r], v + a)
        record["children"].append({"r": r, "d": d, "index": child.get("index"), "status": child["status"]})
    record["status"] = "explored" if record["children"] else "no_surviving_candidate"
    return record


if __name__ == "__main__":
    root = visit(3**3 * 31 * 127 * 281, Fraction(268830171, 2**28), [281], 28)
    result = {"status": "EXPLORATORY_ONLY_NOT_FORMAL", "caveats": [
        "Generic next-prime bound and reserved-seed reduction require Lean proofs.",
        "Primality tests are exploratory; large primes require certificates.",
        "Resource-limited leaves remain open and are not excluded."],
        "elapsed_seconds": round(time.monotonic() - started, 2), "node_count": len(records), "root": root,
        "records": records}
    Path(__file__).with_name("search-281-results.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"elapsed_seconds": result["elapsed_seconds"], "nodes": len(records),
        "root_children": root.get("children"), "unresolved": [r for r in records if r["status"].startswith("unresolved")][:8]}, indent=2))
