#!/usr/bin/env python3
"""Independent exact-byte and integer-arithmetic review; does not run Lean."""
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json
import re

BASE = Path(__file__).resolve().parent
FILES = {
    "CompactCounterexample.lean": "2c186f69c26575a25fdc1826b7b21ac087ce285c7ae58634a0e7987f82928dd9",
    "CompactCounterexample.guard.lean": "cf21f94fdb44eee6ce2c31107acb1d46a25751b14d288c1b3dce42ff8f8f83e9",
}
texts = {}
artifacts = {}
for name, expected in FILES.items():
    data = (BASE / name).read_bytes()
    actual = hashlib.sha256(data).hexdigest()
    assert actual == expected, (name, actual, expected)
    texts[name] = data.decode()
    artifacts[name] = {"path": str(BASE / name), "sha256": actual, "bytes": len(data)}

def without_comments(text):
    return re.sub(r"--[^\n]*", "", re.sub(r"/\-.*?\-/", "", text, flags=re.S))

source = without_comments(texts["CompactCounterexample.lean"])
guard = without_comments(texts["CompactCounterexample.guard.lean"])
forbidden = r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|opaque|set_option)\b"
assert not re.search(forbidden, source + guard)
assert re.findall(r"^import\s+(.*)$", source, re.M) == ["Mathlib"]
assert not re.search(r"\b(?:variable|variables|parameter|parameters)\b", source + guard)

def statements(text):
    result = {}
    for name, typ in re.findall(r"\btheorem\s+(\w+)\s*:\s*(.*?)\s*:=", text, re.S):
        result[name] = re.sub(r"\s+", " ", typ.strip())
    return result

types = statements(source)
guard_types = statements(guard)
assert len(types) == 4 and types == guard_types
for name in types:
    assert f"_root_.Research.Erdos396.CompactCounterexample.{name}" in guard

n, p, bound = 9541773125, 17, 10
assert p > 1 and all(p % d for d in range(2, 5))
digits, quotient = [], n
while quotient:
    digits.append(quotient % p)
    quotient //= p
assert list(reversed(digits)) == [1, 6, 4, 5, 4, 0, 0, 0, 1]
assert all(2 * digit < p for digit in digits)
assert 2 * n < p**bound
rows = [{"index": i, "power": p**i, "remainder": n % p**i,
         "doubled_remainder": 2 * (n % p**i),
         "carry": p**i <= 2 * (n % p**i)} for i in range(1, bound)]
assert not any(row["carry"] for row in rows)
assert n - 1 == p**4 * 114244

def factorial_valuation(m, prime):
    total = 0
    while m:
        m //= prime
        total += m
    return total

def valuation(m, prime):
    assert m > 0
    exponent = 0
    while m % prime == 0:
        exponent += 1
        m //= prime
    return exponent

binomial_v = factorial_valuation(2*n, p) - 2*factorial_valuation(n, p)
window_v = sum(valuation(n-i, p) for i in range(3))
assert binomial_v == 0 and window_v == 4
window = n*(n-1)*(n-2)
assert window % p**4 == 0

docs = [
    {"declaration": "Nat.factorization_choose'", "url": "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Choose/Factorization.html#Nat.factorization_choose'", "review": "For prime p and log p (n+k)<b, counts carries over Ico 1 b in ((n+k).choose k).factorization p. Substitution n=k=9541773125 and b=10 matches exactly."},
    {"declaration": "Nat.log_lt_of_lt_pow", "url": "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Log.html#Nat.log_lt_of_lt_pow", "review": "Requires y!=0 and y<p^b; both are closed arithmetic facts for y=2n."},
    {"declaration": "Nat.descFactorial_eq_prod_range", "url": "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Factorial/BigOperators.html#Nat.descFactorial_eq_prod_range", "review": "The range includes index 1 since 1<3, so n-1 divides the product defining n.descFactorial 3."},
    {"declaration": "Nat.Prime.pow_dvd_iff_le_factorization", "url": "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Factorization/Basic.html#Nat.Prime.pow_dvd_iff_le_factorization", "review": "For prime p and nonzero m, p^k divides m iff k<=m.factorization p. The proof uses .mp in the correct direction with k=4 and m=n.centralBinom."},
    {"declaration": "Nat.centralBinom_eq_two_mul_choose / Nat.centralBinom_ne_zero", "url": "https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Choose/Central.html", "review": "Rewriting yields choose (n+n) n; nonzero is unconditional for every n and closes the factorization theorem prerequisite."},
]

report = {
    "reviewer": "/root/exact_target",
    "reviewed_at_utc": datetime.now(timezone.utc).isoformat(),
    "verdict": "PASS_SOURCE_SEMANTICS_AND_INDEPENDENT_ARITHMETIC",
    "lean_compiled": False,
    "axiom_audit_run": False,
    "source_changed": False,
    "artifacts": artifacts,
    "exact_unconditional_statements": types,
    "guard_types_exact_match": True,
    "guard_integration": "Import-free companion fragment: load after the source in the verification runner. It is not a standalone module.",
    "forbidden_source_tokens_found": [],
    "ambient_variables_or_assumptions": [],
    "independent_arithmetic": {
        "n": n, "prime": p, "prime_trial_division_pass": True,
        "base17_digits_high_to_low": list(reversed(digits)),
        "two_n": 2*n, "cutoff_power": p**bound, "cutoff_strict": True,
        "carry_rows": rows, "offset_quotient": 114244,
        "offset17_valuation": valuation(n-1, p),
        "window17_valuation": window_v,
        "central_binomial17_valuation_by_independent_Legendre_sum": binomial_v,
    },
    "proof_review": [
        "The Kummer cutoff is strictly above log17(2n), so the finite filter omits no possible carry position.",
        "Every predicate in Ico 1 10 is false; decide evaluates only nine small natural arithmetic tests, not the enormous binomial coefficient.",
        "The explicit quotient witnesses 17^4 dividing n-1; divisibility is propagated to the full descending product in the correct direction.",
        "Assuming the full window divides the binomial yields 17^4 dividing the binomial. Prime-power factorization gives 4<=0, contradiction.",
        "All four guards repeat the exact source proposition without hypotheses or weakened endpoints; all source references are fully qualified.",
        "The source imports only Mathlib and has no open-conjecture theorem references, assumptions, unsafe proof escape or native_decide.",
    ],
    "primary_api_sources": docs,
    "same_repository_api_pattern": {
        "repository": "tharunekam/open-math-agents",
        "git_blob_read_independently": "31845ce9df14ea89b6b1d3c8f93ad4651456651a",
        "reported_path": "research/hourly-lean/erdos396/PrimePowerExclusion.lean",
        "review": "The blob independently corroborates the identical dvd_prod_of_mem and pow_dvd_iff_le_factorization call shapes. This review does not assert that path is on current main.",
    },
    "scope": "Certifies the nondivisibility core at one explicit endpoint. It neither proves nor refutes the existential Erdos396 conjecture, and does not formally establish extra selected-prime-payment or prime-power-size properties.",
    "remaining_gate": "Run the exact source plus guard bytes in the pinned Lean/Mathlib environment and inspect the actual theorem axiom report. Current public documentation confirms API shapes but is not a substitute for that pinned compilation.",
}
(BASE / "COMPACT_COUNTEREXAMPLE_REVIEW.json").write_text(json.dumps(report, indent=2) + "\n")

table = "\n".join(f"| {r['index']} | {r['power']:,} | {r['remainder']:,} | {r['doubled_remainder']:,} | false |" for r in rows)
md = f"""# Independent review: compact three-term counterexample

**Verdict: PASS for exact source semantics and independently recomputed integer arithmetic.** This is not a Lean compilation or axiom-audit result. The author’s source and guard files were not modified.

## Frozen artifacts

| File | Bytes | SHA256 |
| --- | ---: | --- |
| CompactCounterexample.lean | {artifacts['CompactCounterexample.lean']['bytes']} | `{FILES['CompactCounterexample.lean']}` |
| CompactCounterexample.guard.lean | {artifacts['CompactCounterexample.guard.lean']['bytes']} | `{FILES['CompactCounterexample.guard.lean']}` |

The four guard statements match the four source propositions exactly after whitespace normalization. They are unconditional statements at n = 9,541,773,125; no variables, extra hypotheses, or changed endpoints are introduced. Every guard names the original theorem through its fully qualified root namespace. The guard is intentionally an import-free fragment to be checked after the source, not a standalone module.

## Mathematical argument

At n = 9,541,773,125, the base-17 digits from high to low are 1, 6, 4, 5, 4, 0, 0, 0, 1. Each digit is at most 8, so doubling causes no carry. The actual Lean proof uses Mathlib’s finite Kummer filter instead of this informal digit observation. Its cutoff is valid because 2n = 19,083,546,250 is strictly below 17^10 = 2,015,993,900,449. Therefore every possible carry position is covered by indices 1 through 9.

| Index | 17^index | n modulo 17^index | Twice the remainder | Carry predicate |
| ---: | ---: | ---: | ---: | --- |
{table}

All nine predicates are false. Independently, the Legendre sum for (2n)! minus twice the sum for n! gives valuation zero at 17. This independent computation uses repeated integer division and does not expand the binomial coefficient.

The exact identity n−1 = 17^4 × 114,244 establishes the second theorem. The offset-one factor is in the product over range 3 defining n.descFactorial 3, so divisibility passes to the complete window. Its valuation at 17 is exactly four: the neighboring factors n and n−2 are both nonmultiples of 17. Assuming the full window divides the central binomial coefficient would imply that 17^4 divides it. The prime-power factorization criterion then gives 4 ≤ 0, a contradiction.

## Source and API review

The cutoff and carry-set signature were checked against the [official Kummer API](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Choose/Factorization.html#Nat.factorization_choose'). The proof substitutes equal summands n and n, and its filtered predicate and half-open index interval match the declaration. The [logarithm API](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Log.html#Nat.log_lt_of_lt_pow) requires a nonzero argument and a strict power bound, both discharged by closed arithmetic.

The [descending-factorial product identity](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Factorial/BigOperators.html#Nat.descFactorial_eq_prod_range) includes the index-one factor because 1 < 3. The [prime-power factorization criterion](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Factorization/Basic.html#Nat.Prime.pow_dvd_iff_le_factorization) is applied from divisibility to an exponent inequality, with the required nonzero proof supplied by the [central-binomial API](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Nat/Choose/Central.html). The same-repository Git object 31845ce9df14ea89b6b1d3c8f93ad4651456651a independently corroborates the two product/divisibility call patterns; this review makes no assertion that its historical path remains on current main.

The source imports Mathlib alone. Its four declarations contain no open-conjecture theorem references, axioms, admitted terms, unsafe declarations, native_decide, or hidden ambient assumptions. The finite `decide` expression evaluates nine tests on explicit natural numbers. The current public documentation confirms API shapes; only the actual pinned compiler can settle elaboration compatibility and the complete axiom dependency report.

## Scope and remaining gate

This proves the stated nondivisibility core at one explicit endpoint, conditional only on successful compilation of the exact bytes. It does not prove or refute the existential Erdős396 conjecture and does not claim formal proofs of the additional selected-prime-payment or prime-power-size properties in the numerical research packet.

The remaining gate is exact-byte compilation together with the named guards and an axiom report in the intended Lean/Mathlib environment. No source fix was identified by this independent review. Reproduce the arithmetic and exact-byte checks with `python3 compact_counterexample_independent_review.py` in this directory.
"""
(BASE / "COMPACT_COUNTEREXAMPLE_REVIEW.md").write_text(md)
for name in ["COMPACT_COUNTEREXAMPLE_REVIEW.json", "COMPACT_COUNTEREXAMPLE_REVIEW.md"]:
    data = (BASE / name).read_bytes()
    print(name, len(data), hashlib.sha256(data).hexdigest())
