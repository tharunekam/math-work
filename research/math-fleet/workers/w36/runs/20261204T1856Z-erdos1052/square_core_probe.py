#!/usr/bin/env python3
"""Finite seed-free square-core experiment. This is not a Lean proof.

The default and maximum bound is p < 100000. All factor inputs and certified
prime factors stay below 2**64. Signed valuations retain the repeated recipient
budget at p while every other odd recipient has capacity one. No extrapolation
to larger p, a global finiteness result, or novelty is asserted.
"""

from collections import Counter
from datetime import datetime, timezone
from functools import lru_cache
import gzip
import hashlib
import json
from pathlib import Path
import time

import sympy

LIMIT = 100000
CERTIFIED_RANGE = 1 << 64


@lru_cache(None)
def factors(n):
    assert 0 < n < CERTIFIED_RANGE
    fs = {int(p): int(e) for p, e in sympy.factorint(n).items()}
    assert all(2 <= p < CERTIFIED_RANGE and sympy.isprime(p) and e > 0
               for p, e in fs.items())
    assert sympy.prod(p ** e for p, e in fs.items()) == n
    return fs


def probe(p):
    state = Counter(factors(p * p + 1))
    state[p] -= 2
    selected = []
    while True:
        positive = [q for q, e in state.items() if q != 2 and e > 0]
        if not positive:
            t, d = state[2], -state[p]
            reason = "abundant_core" if d == 0 or 2 ** t >= 2 * p ** d else "survives"
            result = {"p": p, "reason": reason, "t": t, "remaining_p_budget": d}
            break
        q = max(positive)
        if q == p or state[q] > 1:
            result = {"p": p, "reason": "core_capacity" if q == p else "simple_square",
                      "witness_prime": q, "witness_residual_exponent": state[q]}
            break
        assert not selected or q < selected[-1]
        selected.append(q)
        state[q] -= 1
        successor = factors(q + 1)
        assert all(r == 2 or r < q for r in successor)
        state.update(successor)
    result["forced_simple_primes"] = selected
    result["terminal_signed_valuations"] = {str(q): e for q, e in sorted(state.items()) if e}
    # Independently replay the entire forced prefix as a rational equality.
    left_num = (p * p + 1) * int(sympy.prod(q + 1 for q in selected))
    left_den = p * p * int(sympy.prod(selected))
    right_num = int(sympy.prod(q ** e for q, e in state.items() if e > 0))
    right_den = int(sympy.prod(q ** (-e) for q, e in state.items() if e < 0))
    assert left_num * right_den == right_num * left_den
    return result


def main():
    started = time.monotonic()
    rows = [probe(int(p)) for p in sympy.primerange(3, LIMIT)]
    counts = dict(Counter(row["reason"] for row in rows))
    survivors = []
    for row in rows:
        if row["reason"] == "survives":
            survivor = dict(row)
            survivor["order_of_two"] = int(sympy.n_order(2, row["p"]))
            survivors.append(survivor)
    eligible = [row for row in rows if row["p"] < 20000 and row["p"] % 48 == 17
                and int(sympy.n_order(2, row["p"])) % 8 == 0]
    raw = "".join(json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n"
                  for row in rows).encode()
    out = Path(__file__).parent / "square_core_results"
    out.mkdir(exist_ok=True)
    archive = out / "cases.jsonl.gz"
    with archive.open("wb") as stream:
        with gzip.GzipFile(fileobj=stream, mode="wb", filename="", mtime=0) as compressed:
            compressed.write(raw)
    report = {
        "completed_utc": datetime.now(timezone.utc).isoformat(),
        "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "sympy_version": sympy.__version__,
        "scope": "All odd primes p < 100000; seed-free forced closure for c=p^2 only",
        "prime_count": len(rows), "outcome_counts": counts,
        "survivors": survivors,
        "eligible_seed_primes_below_20000": len(eligible),
        "eligible_seed_outcomes": dict(Counter(row["reason"] for row in eligible)),
        "raw_results_sha256": hashlib.sha256(raw).hexdigest(),
        "archive_sha256": hashlib.sha256(archive.read_bytes()).hexdigest(),
        "all_forced_prefixes_replayed": True,
        "factorization_inputs": factors.cache_info().currsize,
        "primality_method": "sympy.isprime deterministic range below 2^64; not Lean",
        "lean_verified": False, "novelty_claim": False, "root_complete": False,
        "elapsed_seconds": round(time.monotonic() - started, 6),
    }
    (out / "summary.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "survivors"}))
    print(json.dumps({"surviving_p": [row["p"] for row in survivors]}))


if __name__ == "__main__":
    main()
