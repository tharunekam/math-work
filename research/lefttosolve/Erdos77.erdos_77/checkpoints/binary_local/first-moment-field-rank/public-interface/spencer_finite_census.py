"""Finite endpoints for the Spencer local-lemma specialization, in exact integers."""
from hashlib import sha256
from math import comb, factorial
import json


def stamp(n):
    raw = n.to_bytes((n.bit_length()+7)//8, "big")
    return {"bits": n.bit_length(), "sha256_unsigned_big_endian": sha256(raw).hexdigest()}


def sample(k):
    t = k//2-1
    n = k*2**t
    e = comb(k, 2)
    lhs = 6*(e*comb(n, k-2)+1)
    rhs = 2**e
    return {"k": k, "t": t, "admissible_with_3": lhs <= rhs,
            "lhs": stamp(lhs), "rhs": stamp(rhs)}


scanned = [sample(k) for k in range(2, 249, 2)]
assert [r["k"] for r in scanned if r["admissible_with_3"]] == [248]
k = 248
gap_lhs = 144*k**4*(k**k)**2
gap_rhs = 8**k*factorial(k)**2
assert gap_lhs <= gap_rhs
assert 121*129**4 <= 128*128**4
print(json.dumps({"method": "integer sufficient criterion after replacing exp(1) by 3",
    "range": [2, 248, 2], "even_values_tested": len(scanned), "first_admissible": 248,
    "last_failure": scanned[-2], "first_success": scanned[-1],
    "induction_base": {"k": k, "lhs": stamp(gap_lhs), "rhs": stamp(gap_rhs)},
    "induction_step": {"lhs": 121*129**4, "rhs": 128*128**4}}, indent=2))
