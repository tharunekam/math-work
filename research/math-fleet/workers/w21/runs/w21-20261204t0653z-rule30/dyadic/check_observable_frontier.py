"""Exact finite sanity check for the proved uniform observable-frontier statement.

Boolean monomials are squarefree supports. A local observable is a set
of translation-normalized monomials; duplicate terms cancel in GF(2).
This does not test or claim the Rule30 center nonperiodicity target.
"""
from pathlib import Path
import hashlib
import json
from datetime import datetime, timezone


def xor_insert(out, term):
    if term in out:
        out.remove(term)
    else:
        out.add(term)


def mul(a, b):
    out = set()
    for x in a:
        for y in b:
            xor_insert(out, x | y)
    return out


def local_rule(i):
    return {
        frozenset((i - 1,)),
        frozenset((i,)),
        frozenset((i + 1,)),
        frozenset((i, i + 1)),
    }


def pullback(observable):
    out = set()
    for support in observable:
        polynomial = {frozenset()}
        for i in sorted(support):
            polynomial = mul(polynomial, local_rule(i))
        for term in polynomial:
            assert term, "No constant term is allowed in a finite spatial sum."
            left = min(term)
            normalized = frozenset(j - left for j in term)
            xor_insert(out, normalized)
    return out


def evaluate(observable, support):
    result = 0
    if not support:
        return result
    for monomial in observable:
        for shift in range(min(support), max(support) - max(monomial) + 1):
            result ^= all(shift + j in support for j in monomial)
    return result


def step(support):
    if not support:
        return set()
    return {
        j for j in range(min(support) - 1, max(support) + 2)
        if ((j - 1 in support) ^ ((j in support) or (j + 1 in support)))
    }


def main():
    observable = {frozenset((0,))}
    records = []
    for n in range(5):
        diameter = max(max(s) for s in observable)
        expected = 0 if n == 0 else 2 * n - 1
        assert diameter == expected
        terms = sorted([sorted(s) for s in observable])
        for mask in range(64):
            support = {j for j in range(6) if (mask >> j) & 1}
            row = support
            for _ in range(n):
                row = step(row)
            assert evaluate(observable, support) == len(row) % 2
        records.append({
            "iterate": n, "diameter": diameter,
            "number_of_normalized_terms": len(terms),
            "top_terms": [s for s in terms if s[-1] == diameter],
            "normalized_terms_sha256": hashlib.sha256(
                json.dumps(terms, separators=(",", ":")).encode()
            ).hexdigest(),
            "finite_seed_checks": 64,
        })
        if n < 4:
            observable = pullback(observable)
    source = Path(__file__).read_bytes()
    receipt = {
        "completed_at": datetime.now(timezone.utc).isoformat(),
        "scope": "Finite symbolic sanity checks; general theorem is the separate ordinary proof.",
        "script_sha256": hashlib.sha256(source).hexdigest(),
        "records": records,
        "full_target_proved": False,
        "lean_verified": False,
    }
    dest = Path(__file__).with_name("observable-frontier-check.json")
    dest.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({
        "result": "PASS",
        "diameters": [r["diameter"] for r in records],
        "finite_seed_checks": sum(r["finite_seed_checks"] for r in records),
        "receipt": str(dest),
    }))


if __name__ == "__main__":
    main()

