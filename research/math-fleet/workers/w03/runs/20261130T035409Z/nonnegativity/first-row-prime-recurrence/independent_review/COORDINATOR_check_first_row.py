"""Eight fixed states through degree seven, via Euler products and algebraic roots."""
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
SOURCE_HASH = "f7ec99b62fb8808b484740313466a2d371098e933f5ff4aaac963e57d5af1bed"
MANIFEST_HASH = "54bfd757719b3627a4736ca5f4b7cdb1acfebdb58b37af4a3da7da3496de8d35"
assert sha256((PACKET / "FIRST_ROW_PRIME_RECURRENCE.md").read_bytes()).hexdigest() == SOURCE_HASH
assert sha256((PACKET / "MANIFEST.json").read_bytes()).hexdigest() == MANIFEST_HASH
manifest = json.loads((PACKET / "MANIFEST.json").read_bytes())
for row in manifest["files"]:
    data = (PACKET / row["path"]).read_bytes()
    assert len(data) == row["bytes"] and sha256(data).hexdigest() == row["sha256"]
for row in manifest["input_bindings"]:
    assert sha256((PACKET / row["path"]).read_bytes()).hexdigest() == row["sha256"]

N = 7
PRIMES = (3, 5, 7)


def mul(a, b):
    return [sum((a[k] * b[n-k] for k in range(n+1)), F(0)) for n in range(N+1)]


def coefficients(selected):
    # Build the literal finite Euler product, never logarithms or their recurrence.
    divisors = [(1, 1)]
    for p in selected:
        divisors += [(p*d, -sign) for d, sign in divisors]
    R = [F(1)] + [F(0)] * N
    for d, sign in divisors:
        if d > N:
            continue
        factor = [F(0)] * (N+1)
        factor[0] = F(1)
        if sign == 1:
            factor[d] = F(-1)
        else:
            for j in range(d, N+1, d):
                factor[j] = F(1)
        R = mul(R, factor)
    half, invhalf = [F(1)], [F(1)]
    for n in range(1, N+1):
        half.append((R[n] - sum((half[k]*half[n-k] for k in range(1, n)), F(0))) / 2)
        invhalf.append(-sum((half[k]*invhalf[n-k] for k in range(1, n+1)), F(0)))
    assert mul(half, half) == R
    assert mul(half, invhalf) == [F(1)] + [F(0)] * N
    return ([invhalf[n]-half[n] for n in range(N+1)],
            [(invhalf[n]+half[n])/2 for n in range(N+1)])


def weight(selected, primes=PRIMES):
    value = F(1)
    for p in primes:
        value *= F(1 if p in selected else p, p+1)
    return value


states = [frozenset(p for p, yes in zip(PRIMES, flags) if yes) for flags in product((False, True), repeat=3)]
series = {state: coefficients(state) for state in states}
assert sum((weight(state) for state in states), F(0)) == 1
first3 = first7 = gram37 = beta4 = F(0)
rows = []
for state in states:
    a, b = series[state]
    assert a[:3] == [F(0), F(1), F(1, 2)]
    assert b[:3] == [F(1), F(0), F(1, 8)]
    g3, g7 = -a[3], -a[7]
    assert g3 == -F(3, 8) + int(3 in state)
    assert g7 == -F(231, 1024)-F(int(3 in state), 128)+F(int(5 in state), 8)+int(7 in state)
    w = weight(state)
    first3 += w*a[3]
    first7 += w*a[7]
    gram37 += w*g3*g7
    beta4 += w*b[4]
    rows.append({"selected_odd_primes": sorted(state), "probability": str(w), "g3": str(g3), "g7": str(g7)})
assert (first3, first7, gram37, beta4) == (F(1, 8), F(251, 3072), F(215, 24576), F(7, 128))
covariance = gram37 - first3*first7
assert covariance == -F(3, 2048) == -F(1, 128)*F(1, 4)*F(3, 4)
assert gram37 > 0

extension_checks = 0
for p in PRIMES:
    for state in states:
        if p in state:
            continue
        a, b = series[state]
        new_a, new_b = series[state | {p}]
        for n in range(N+1):
            expected_a = sum((a[n-p*m]*b[m]-b[n-p*m]*a[m] for m in range(n//p+1)), F(0))
            expected_b = sum((b[n-p*m]*b[m]-a[n-p*m]*a[m]/4 for m in range(n//p+1)), F(0))
            assert (new_a[n], new_b[n]) == (expected_a, expected_b)
        extension_checks += 1
before3 = sum((weight(state, (5, 7))*series[state][0][3] for state in states if 3 not in state), F(0))
before7 = sum((weight(state, (5, 7))*series[state][0][7] for state in states if 3 not in state), F(0))
assert before3 == F(3, 8) and before7 == F(245, 3072)
assert first3-before3 == -F(1, 4) and first7-before7 == F(1, 512)
author = json.loads((PACKET / "FIRST_ROW_CHECK_RESULT.json").read_bytes())
scalars = {"A_1_3": first3, "A_1_7": first7, "A_3_7": gram37,
           "A_3_7_minus_A_1_3_times_A_1_7": covariance, "beta_4": beta4,
           "a_7_without_prime_three": before7,
           "prime_three_change_degree_3": first3-before3, "prime_three_change_degree_7": first7-before7}
assert all(value == F(author[key]) for key, value in scalars.items())
result = {"verdict": "PASS_independent_eight_state_degree_seven_replay", "reviewer": "/root/coordinator_adapter",
          "source_sha256": SOURCE_HASH, "author_manifest_sha256": MANIFEST_HASH,
          "method": "literal Euler factors, algebraic square root and reciprocal; no logarithmic recurrence",
          "states": rows, "maximum_degree": N, "prime_extension_background_pairs": extension_checks,
          "scalars": {key: str(value) for key, value in scalars.items()},
          "all_author_scalars_match": True, "author_code_imported": False,
          "large_engine_or_range_scan": False, "universal_proof_from_finite_rows": False,
          "first_row_nonnegativity_claim": False, "full_coefficient_sign_claim": False, "lean_claim": False}
data = (json.dumps(result, indent=2, sort_keys=True) + "\n").encode()
destination = HERE / "COORDINATOR_FIRST_ROW_REPLAY.json"
if destination.exists():
    assert destination.read_bytes() == data, "frozen replay differs"
else:
    with destination.open("xb") as handle:
        handle.write(data)
print(json.dumps({"verdict": result["verdict"], "states": len(states), "maximum_degree": N,
                  "result_sha256": sha256(data).hexdigest()}, indent=2))
