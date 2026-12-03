#!/usr/bin/env python3
"""Independent bindings and one fixed witness; no search or universal inference."""
from pathlib import Path
from fractions import Fraction
from math import prod
import hashlib
import json

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent

def record(path):
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

manifest = json.loads((PACKET / "MANIFEST.json").read_text())
bindings = []
for entry in manifest["files"] + manifest["inputs"]:
    actual = record(PACKET / entry["path"])
    assert all(actual[key] == entry[key] for key in actual)
    bindings.append({"path": entry["path"], **actual})

def primes_dividing(n):
    return [p for p in range(2, n + 1) if n % p == 0
            and all(p % d for d in range(2, p))]

def v(n, p):
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    return count

# Only the predeclared witness, checked directly from each literal pivot guard.
states = [(65, 66), (70, 13), (80, 7), (96, 5), (128, 3)]
pivots = [13, 7, 5, 3]
for (x, limit), (y, next_limit), pivot in zip(states, states[1:], pivots):
    actual = max((p for p in primes_dividing(x) if 128 % p), default=0)
    assert actual == pivot == next_limit and 2 < pivot < limit
    assert y * pivot == x * (pivot + 1)
assert not [p for p in primes_dividing(128) if 128 % p]
assert states[3][0] < 128 and states[4][0] == 128
assert 65 * prod(p + 1 for p in pivots) == 128 * prod(pivots) == 174720
assert sum(v(p + 1, 2) for p in pivots) == 7
edges = [(p, r) for p in pivots for r in primes_dividing(p + 1) if r != 2]
assert edges == [(13, 7), (5, 3)]
roots = [p for p in pivots if 65 % p == 0]
assert roots == [13, 5]
for r in sorted(set(pivots + primes_dividing(65))):
    assert v(65, r) + sum(v(p + 1, r) for p in pivots) == int(r in pivots)
assert prod(Fraction(p, p + 1) for p in pivots) == Fraction(65, 128)
assert primes_dividing(65) == [5, 13]

result = {
    "status": "PASS_INDEPENDENT_BINDINGS_AND_ONE_PREDECLARED_WITNESS",
    "repository": "tharunekam/open-math-agents",
    "manifest": record(PACKET / "MANIFEST.json"),
    "bindings": bindings,
    "witness": {"c": 1, "a": 6, "states_through_first_arrival": states,
                "budget": 7, "pivots": pivots, "edges": edges,
                "roots": roots, "balance_integer": 174720,
                "normalized_product": "65/128", "necessary_B": 5},
    "author_checker_executed": False,
    "universal_claims_depend_on_ordinary_proof_review": True,
    "H3_proved": False, "native_runs": 0, "remote_access": False,
    "exponent_scan": False,
}
with (HERE / "TRIAGE_FOREST_WITNESS_RESULT.json").open("x") as output:
    json.dump(result, output, indent=2)
    output.write("\n")
print(json.dumps({"status": result["status"], "bound_files": len(bindings)}))
