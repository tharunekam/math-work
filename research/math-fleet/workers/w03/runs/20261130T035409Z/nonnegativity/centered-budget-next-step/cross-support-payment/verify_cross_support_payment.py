#!/usr/bin/env python3
"""Exact constants for the proved donor families; no coefficient range scan."""
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
INPUTS = {
    "../CENTERED_COMPONENT_ALLOCATION.md":
        "74cdd21429dbd115ee8357485d9207cd8f0ba991e9bcee85480bca6da908218b",
    "../MANIFEST.json":
        "0cc4cde75be9a9702c08dc36014d21bb62903b1280e8349b7a01a6625f948584",
    "../independent_review/TRIAGE_COMPONENT_ALLOCATION_REVIEW.json":
        "903e32617c16c100505196f47fcbdaebb6f3cc0d1fdcb725697429f469e38637",
    "../../first-row-budget-continuation/FIRST_ROW_CENTERED_BUDGET.md":
        "aef1dc9d6b607f1d90a22b4c23a2a427e8a2fe1a5bdafc11560f0df63407c2dd",
}
for path, expected in INPUTS.items():
    assert sha256((HERE/path).read_bytes()).hexdigest() == expected


def odd_prime_support(n):
    ans = []
    while n % 2 == 0:
        n //= 2
    p = 3
    while p*p <= n:
        if n % p == 0:
            ans.append(p)
            while n % p == 0:
                n //= p
        p += 2
    if n > 1:
        ans.append(n)
    return ans


def rho(n, excluded=()):
    v = Q(1)
    for p in odd_prime_support(n):
        if p not in excluded:
            v /= p+1
    return v


def s_constant(k, e):
    off = odd_prime_support(e)
    return sum(rho(u,off)*rho(k-u,off)/Q(u*(k-u))
               for u in range(1,k))


assert s_constant(2,5) == 1
assert s_constant(4,5) == Q(5,12)
assert s_constant(8,13) == Q(733,5040)
assert s_constant(8,7) >= Q(2,7)

factor_bounds = {
    "K2_two_primes":Q(35,48)**2,
    "K4_one_prime":Q(5,6)**2,
    "K4_two_primes_without5":Q(77,96)**2,
    "K4_two_primes_with5_second_at_least17":Q(85,108)**2,
    "K8_prime_at_least13":Q(733,630)*Q(13,14)**2,
    "K8_prime7_endpoint_lower_bound":Q(16,7)*Q(7,8)**2,
}
assert factor_bounds["K2_two_primes"] > Q(1,2)
for key in ("K4_one_prime","K4_two_primes_without5",
            "K4_two_primes_with5_second_at_least17"):
    assert factor_bounds[key] > Q(3,5)
assert factor_bounds["K8_prime_at_least13"] == Q(123877,123480) > 1
assert factor_bounds["K8_prime7_endpoint_lower_bound"] == Q(7,4) > 1
assert (4*55+1) % 3 != 0
assert (4*65+1)//3 == 87 == 3*29

# The sole exceptional negative source in the K4 proof.
s,e = 47,35
assert 3*s-1 == 4*e
b = Q(s*(s-1),24*(s+1)**3)
d35 = Q(e,8)*rho(e)**2*s_constant(4,e)
# These are two ordered pairs, each at degree 140 before h1 contributes x.
d7_pair = Q(7**3,8)*2*Q(rho(28),28)*Q(rho(112),112)
assert rho(28) == rho(112) == Q(1,8)
assert d35 == Q(175,221184)
assert d7_pair == Q(7,16384)
assert b == Q(1081,1327104)
assert d35+d7_pair-b == Q(67,165888) > 0

result = {
    "status":"PASS_TARGETED_EXACT_CHECKS",
    "repository":"tharunekam/open-math-agents",
    "input_bindings":[{"path":p,"sha256":h} for p,h in INPUTS.items()],
    "finite_pair_constants":{
        "S2":"1","S4":"5/12","S8_no_small_overlap":"733/5040",
        "S8_prime7_actual":str(s_constant(8,7)),
    },
    "factor_bounds":{k:str(v) for k,v in factor_bounds.items()},
    "K4_exhaustion":{
        "e35_source":47,"e55_nonintegral":True,
        "e65_source":87,"source87_factorization":[3,29],
        "source87_moebius":1,
    },
    "source47":{
        "cubic_loss":str(b),"support35_donor":str(d35),
        "support7_ordered_pairs":[[28,112],[112,28]],
        "support7_donor":str(d7_pair),"strict_surplus":str(d35+d7_pair-b),
    },
    "generic_criterion_and_disjointness":"Symbolic proof in the report, not a finite inference.",
    "complete_first_row_computed":False,
    "range_scan":False,"density_or_infinitude_claim":False,
    "native_verification":False,"remote_access":False,
}
(HERE/"CROSS_SUPPORT_PAYMENT_RESULT.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({"status":result["status"],"source47_surplus":str(d35+d7_pair-b),
                  "K8_uniform_factor":str(factor_bounds["K8_prime_at_least13"])}))
