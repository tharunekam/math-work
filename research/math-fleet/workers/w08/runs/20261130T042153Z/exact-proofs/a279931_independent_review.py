#!/usr/bin/env python3
"""Independent trial division of the 500 witnesses parsed from frozen Lean."""
from pathlib import Path
from datetime import datetime, timezone
from math import isqrt
import hashlib
import json
import re
import subprocess

BASE = Path(__file__).resolve().parent
REPO = BASE.parent / "open-math-agents"
SHA = "1144874aac7080277ed3991afcbee09b1b447a7ffbc9a6486c40f9d88a37b178"
PIN = "3b6b263ff8e2e361638a5e5ba920cb7989d174dc"
proof = (BASE / "oeis-a279931.R1.H1.lean").read_bytes()
assert hashlib.sha256(proof).hexdigest() == SHA
text = proof.decode()
assert text.startswith("import OMAReductions.R_oeis_a279931_R1\n")
assert "theorem OMA.solution : OMA.R_oeis_a279931_R1.H1 := by" in text
code = re.sub(r"/\-.*?\-/", "", text, flags=re.S)
assert not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|opaque)\b", code)
assert len(re.findall(r"\btheorem\b", code)) == 1
primes = [int(x) for x in re.findall(r"^  · exact ⟨([0-9]+), by norm_num⟩$", text, re.M)]
assert len(primes) == 500
certificate = json.loads((BASE / "A279931_WITNESSES.json").read_text())
assert certificate == [{"n": n, "p": p} for n, p in enumerate(primes, 1)]
rows = []
tests = 0
for n, p in enumerate(primes, 1):
    assert n*n < p < (n+1)*(n+1), (n, p)
    assert p >= 2
    for d in range(2, isqrt(p)+1):
        tests += 1
        assert p % d, (n, p, d)
    rows.append({"n": n, "p": p, "trial_divisors_through": isqrt(p),
                 "lower_margin": p-n*n, "upper_margin": (n+1)*(n+1)-p})
source = subprocess.check_output(["git", "show", PIN+":reductions/oeis-a279931.R1.lean"], cwd=REPO)
expected = "def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 500 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2"
assert expected in source.decode()
report = {
    "reviewer": "/root/exact_target", "reviewed_at_utc": datetime.now(timezone.utc).isoformat(),
    "status": "PASS_EXACT_SOURCE_AND_INDEPENDENT_TRIAL_DIVISION",
    "target": "oeis-a279931.R1.H1", "proof_sha256": SHA, "proof_bytes": len(proof),
    "source_main": PIN, "source_reduction_sha256": hashlib.sha256(source).hexdigest(),
    "exact_H1": expected, "range_inclusive": [1, 500], "witness_count": len(primes),
    "witness_json_exactly_matches_Lean": True, "first_witness": rows[0], "last_witness": rows[-1],
    "all_witnesses_prime_by_independent_trial_division": True,
    "all_strict_inequalities_pass": True, "trial_divisions": tests,
    "maximum_prime": max(primes), "maximum_trial_divisor": max(map(isqrt, primes)),
    "proof_review": [
        "The theorem refers to the exact existing H1; no replacement proposition or extra hypothesis is introduced.",
        "The positive lower endpoint excludes n=0; the upper endpoint includes n=500. Exactly 500 ordered case witnesses are present.",
        "Each branch supplies a positive prime and both strict inequalities, to be proved by ordinary norm_num after interval_cases.",
        "No admitted term, axiom, unsafe declaration, native_decide, inherited open theorem reference, or checker modification occurs.",
    ],
    "lean_compiled": False, "axiom_audit_run": False, "source_changed": False,
    "scope": "Formal certificate candidate for the pre-existing finite range 1<=n<=500. Does not prove the unbounded Legendre conjecture or improve an empirical bound.",
    "remaining_gate": "Actual exact-byte Lean compilation and axiom audit in the normal checker.",
    "rows": rows,
}
(BASE / "A279931_INDEPENDENT_REVIEW.json").write_text(json.dumps(report, indent=2)+"\n")
md = f"""# Independent review: prime witnesses between successive squares

**PASS: exact source statement and all 500 independently checked witnesses.** This report does not claim Lean compilation or an axiom-audit result.

The frozen proof `oeis-a279931.R1.H1.lean` has SHA256 `{SHA}` and {len(proof)} bytes. Its import and theorem type are exactly the existing reduction H1 at main `{PIN}`. That H1 quantifies over every natural n with 0 < n ≤ 500 and requires a prime strictly between n² and (n+1)². No hypothesis, endpoint, inequality direction, or target type was changed.

I independently parsed all 500 numerical witnesses directly from the Lean file, then checked every integer divisor from 2 through the square root of each witness. All {tests:,} trial divisions passed. Both strict inequalities passed for every n from 1 through 500, and the witness JSON agrees exactly with the Lean bytes. The first witness is p=2 for n=1; the last is p=250,007 for n=500. The largest trial divisor was 500.

The source uses `interval_cases` followed by explicit existential witnesses and ordinary `norm_num`. It contains one final theorem at the exact required type and has no admitted term, additional axiom, unsafe declaration, native computation escape, or reference to an unproved parent theorem. The n=0 case is excluded by the target's positive hypothesis; n=500 is included and has its own witness.

The existing reduction and the submitted candidate are sufficient to assess statement fidelity. The result is a formal-certificate candidate for an already stated finite range. It does not settle Legendre's unbounded conjecture, and this review makes no empirical-record claim. The remaining gate is actual exact-byte compilation and the normal checker's axiom report.

Detailed rows and source hashes are recorded in `A279931_INDEPENDENT_REVIEW.json`. Reproduce the independent exact-byte and arithmetic checks with `python3 a279931_independent_review.py` in this directory. The author's frozen Lean file was not edited.
"""
(BASE / "A279931_INDEPENDENT_REVIEW.md").write_text(md)
for name in ["A279931_INDEPENDENT_REVIEW.json", "A279931_INDEPENDENT_REVIEW.md"]:
    data = (BASE/name).read_bytes()
    print(name, len(data), hashlib.sha256(data).hexdigest())
