#!/usr/bin/env python3
"""Eight actual-cutoff rows, degree <=7; no imported coefficient engine."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
INPUTS = {
    "../complete-mean-operator/FULL_POWER_HALF_KERNEL_AND_CONE_OBSTRUCTIONS.md":
        "312ee420cd7d764c90e5c802d8c48b5c3a90d5d17e41ccb43a1ebdf370f9510e",
    "../entrywise-quarter-obstruction/ENTRYWISE_QUARTER_OBSTRUCTION.md":
        "e074dc255a2356eb92e1946b24fd0450afb7a12ac52020f477b487cfee96cff5",
}
for name, digest in INPUTS.items():
    assert sha256((HERE / name).read_bytes()).hexdigest() == digest

N = 7
PRIMES = (3, 5, 7)


def series(selected):
    divisors = [(1, 1)]
    for p in selected:
        divisors += [(p * d, -mu) for d, mu in divisors]
    # log R = -sum_k Y_k x^k/k, computed from literal divisor factors.
    y = [0] + [
        sum(mu * d for d, mu in divisors if k % d == 0)
        for k in range(1, N + 1)
    ]
    for k in range(1, N + 1):
        product = 1
        for p in selected:
            product *= 1 - p if k % p == 0 else 1
        assert y[k] == product
    powers = {}
    for alpha in (Q(1, 2), Q(-1, 2)):
        f = [Q(1)]
        for n in range(1, N + 1):
            f.append(sum((-alpha * y[k]) * f[n-k]
                         for k in range(1, n+1)) / n)
        powers[alpha] = f
    plus, minus = powers[Q(1, 2)], powers[Q(-1, 2)]
    a = [minus[n] - plus[n] for n in range(N+1)]
    b = [(minus[n] + plus[n]) / 2 for n in range(N+1)]
    return a, b


def weight(selected, primes=PRIMES):
    result = Q(1)
    for p in primes:
        result *= Q(1 if p in selected else p, p+1)
    return result


states = [frozenset(c) for size in range(4)
          for c in combinations(PRIMES, size)]
values = {s: series(s) for s in states}
e3 = e7 = e37 = beta4 = Q(0)
for selected in states:
    a, b = values[selected]
    i3, i5, i7 = (int(p in selected) for p in PRIMES)
    assert -a[3] == -Q(3, 8) + i3
    assert -a[7] == -Q(231, 1024) - Q(1, 128)*i3 + Q(1, 8)*i5 + i7
    w = weight(selected)
    e3 += w * a[3]
    e7 += w * a[7]
    e37 += w * a[3] * a[7]
    beta4 += w * b[4]

assert (e3, e7, e37, beta4) == (
    Q(1, 8), Q(251, 3072), Q(215, 24576), Q(7, 128))
covariance = e37 - e3 * e7
assert covariance == -Q(3, 2048)

# Every background subset of {5,7}; adjoining 3 through degree 7.
before3 = before7 = Q(0)
for selected in states:
    if 3 in selected:
        continue
    a, b = values[selected]
    new_a, new_b = values[selected | {3}]
    for n in range(N+1):
        ac = sum(a[n-3*m]*b[m]-b[n-3*m]*a[m]
                 for m in range(n//3+1))
        bc = sum(b[n-3*m]*b[m]-a[n-3*m]*a[m]/4
                 for m in range(n//3+1))
        assert new_a[n] == ac and new_b[n] == bc
    w = weight(selected, (5, 7))
    before3 += w * a[3]
    before7 += w * a[7]
assert before3 == Q(3, 8) and before7 == Q(245, 3072)
assert e3-before3 == -Q(1, 4)
assert e7-before7 == Q(1, 512)

result = {
    "status": "PASS_eight_actual_cutoff_rows",
    "repository": "tharunekam/open-math-agents",
    "input_bindings": [{"path": p, "sha256": h} for p, h in INPUTS.items()],
    "odd_primes": list(PRIMES),
    "number_of_squarefree_states": len(states),
    "maximum_degree": N,
    "A_1_3": str(e3),
    "A_1_7": str(e7),
    "A_3_7": str(e37),
    "A_3_7_minus_A_1_3_times_A_1_7": str(covariance),
    "beta_4": str(beta4),
    "a_7_without_prime_three": str(before7),
    "prime_three_change_degree_3": str(e3-before3),
    "prime_three_change_degree_7": str(e7-before7),
    "literal_divisor_logarithm_used": True,
    "prime_extension_identity_checked_for_all_four_background_states": True,
    "universal_claims_supported_by_symbolic_proof_not_finite_rows": True,
    "entry_negativity_claim": False,
    "first_row_nonnegativity_theorem": False,
    "full_sign_claim": False,
    "range_scan": False,
    "lean_claim": False,
}
(HERE / "FIRST_ROW_CHECK_RESULT.json").write_text(
    json.dumps(result, indent=2) + "\n")
print(json.dumps({"status": result["status"], "covariance": str(covariance)}))
