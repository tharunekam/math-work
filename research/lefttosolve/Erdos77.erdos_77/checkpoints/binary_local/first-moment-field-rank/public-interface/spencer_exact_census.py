"""Reproduce the finite part of the exact real local-lemma threshold."""
from math import comb
import hashlib
import json


def offset(k):
    if k in (4, 6):
        return 2
    return int((k%2 == 0 and k <= 244) or (k%2 == 1 and k <= 15))


def ratio(k, t):
    E = comb(k, 2)
    return (2**E, 2*(E*comb(k*2**t, k-2)+1), k, t)


def stamp(v):
    return hashlib.sha256(v.to_bytes((v.bit_length()+7)//8, "big")).hexdigest()


def summarize(r):
    n, d, k, t = r
    return {"k":k, "t":t, "floor_ratio_times_1e12":n*10**12//d,
            "numerator_sha256":stamp(n), "denominator_sha256":stamp(d)}


minimum_pass, maximum_fail = None, None
passes, failures = 0, 0
for k in range(2, 248):
    bad = max(0, k//2-offset(k))
    if bad:
        a = ratio(k, bad-1)
        assert 11*a[1] <= 4*a[0]
        passes += 1
        if minimum_pass is None or a[0]*minimum_pass[1] < minimum_pass[0]*a[1]:
            minimum_pass = a
    b = ratio(k, bad)
    assert 10*b[0] < 27*b[1]
    failures += 1
    if maximum_fail is None or b[0]*maximum_fail[1] > maximum_fail[0]*b[1]:
        maximum_fail = b
print(json.dumps({"finite_k": [2,247], "finite_k_count":246, "last_admissible_tests":passes,
                  "first_inadmissible_tests":failures, "minimum_passing_ratio":summarize(minimum_pass),
                  "maximum_failing_ratio":summarize(maximum_fail)},indent=2))
