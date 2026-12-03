#!/usr/bin/env python3
"""Two exact edge cases and one four-state mixed remainder; no coefficient scan."""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from math import comb, factorial
import json

HERE = Path(__file__).resolve().parent
INPUTS = {
    "../first-row-budget-continuation/FIRST_ROW_CENTERED_BUDGET.md":
        "aef1dc9d6b607f1d90a22b4c23a2a427e8a2fe1a5bdafc11560f0df63407c2dd",
    "../first-row-budget-continuation/MANIFEST.json":
        "43b22f467b807bb8f5341146f5d2d45796256a0cc6464ad4186ed870a6efd095",
    "../first-row-budget-continuation/independent_review/INTEGRALITY_CENTERED_BUDGET_REVIEW.json":
        "c77c76372cbc3ff6ca96e22b49351cc67e1bbcf09d3d08f614638ed415bb1bdb",
}
for path, expected in INPUTS.items():
    assert sha256((HERE/path).read_bytes()).hexdigest() == expected

N = 19


def zero():
    return [Q(0)]*(N+1)


def plus(a,b):
    return [x+y for x,y in zip(a,b)]


def scale(a,k):
    return [k*x for x in a]


def times(a,b):
    return [sum(a[i]*b[n-i] for i in range(n+1)) for n in range(N+1)]


def exp_series(a):
    assert a[0] == 0
    result = [Q(1)]
    for n in range(1,N+1):
        result.append(sum(k*a[k]*result[n-k] for k in range(1,n+1))/n)
    return result


def twice_sinh_half(a):
    return plus(exp_series(scale(a,Q(1,2))),
                scale(exp_series(scale(a,-Q(1,2))),-1))


def z_moment(p,order):
    t = Q(1,p+1)
    return (1-t)*t**order+t*(t-1)**order


# Mean-log coefficients needed for the two edge cases. Nothing above degree5
# can affect h3 or h5; the rest of this vector is zero by design.
ell5 = zero()
ell5[1:6] = [Q(1),Q(1,2),Q(1,12),Q(1,4),Q(1,30)]
h = scale(twice_sinh_half(ell5),Q(1,2))
assert h[3] == Q(1,16)
assert h[5] == Q(29,768)
edges = {}
for p in (3,5):
    cubic = Q(p*(p-1),24*(p+1)**3)
    variance = Q(p,4*(p+1)**2)*h[p]
    edges[str(p)] = {
        "h_p":str(h[p]),"negative_cubic_magnitude":str(cubic),
        "own_variance_at_3p":str(variance),
        "complete_repeated_component_at_3p":str(variance-cubic),
    }
assert Q(edges["3"]["complete_repeated_component_at_3p"]) == -Q(1,1024)
assert Q(edges["5"]["complete_repeated_component_at_3p"]) == -Q(845,331776)

c7 = Q(comb(12,6),4**6)
assert c7 == Q(231,1024)
assert 3*c7 < Q(3,4)
assert Q(6) < Q(105,16)

# By the support proof, only the leading centered coefficients at3 and5 and
# ell through3 can enter the complete mixed remainder at degrees<=19.
ell3 = zero()
ell3[1:4] = [Q(1),Q(1,2),Q(1,12)]


def centered_mgf(p,sign):
    result = zero()
    for order in range(N//p+1):
        result[p*order] = z_moment(p,order)*Q(sign,2)**order/factorial(order)
    return result


def without_constant(a):
    b = a[:]
    b[0] -= 1
    return b


positive_product = times(without_constant(centered_mgf(3,1)),
                         without_constant(centered_mgf(5,1)))
negative_product = times(without_constant(centered_mgf(3,-1)),
                         without_constant(centered_mgf(5,-1)))
mixed = plus(times(exp_series(scale(ell3,Q(1,2))),positive_product),
             scale(times(exp_series(scale(ell3,-Q(1,2))),negative_product),-1))

# A separate four-state calculation of the same interaction, retaining the
# entire truncated sinh instead of selecting only moments four and five.
state_replay = zero()
baseline = twice_sinh_half(ell3)
for i3 in (0,1):
    for i5 in (0,1):
        w = Q(1 if i3 else 3,4)*Q(1 if i5 else 5,6)
        x = zero(); x[3] = Q(1,4)-i3
        y = zero(); y[5] = Q(1,6)-i5
        interaction = plus(
            plus(twice_sinh_half(plus(plus(ell3,x),y)),
                 scale(twice_sinh_half(plus(ell3,x)),-1)),
            plus(scale(twice_sinh_half(plus(ell3,y)),-1),baseline))
        state_replay = plus(state_replay,scale(interaction,w))
assert state_replay == mixed
assert mixed[:17] == [0]*17
assert mixed[17] == Q(5,12288)
assert mixed[19] == -Q(5,294912)
assert 6*z_moment(3,2)*z_moment(5,2) == Q(5,32)
assert 10*z_moment(3,3)*z_moment(5,2) == -Q(25,192)
assert mixed[19] == Q(5,98304)-Q(5,73728)

result = {
    "status":"PASS_TARGETED_EXACT_CHECKS",
    "repository":"tharunekam/open-math-agents",
    "input_bindings":[{"path":p,"sha256":h} for p,h in INPUTS.items()],
    "small_edge_cases":edges,
    "all_support_proof_constants":{
        "c7":str(c7),"three_c7":str(3*c7),
        "prime_bound_threshold":"3c7 < 3/4",
        "composite_squared_comparison":"6 < 105/16",
    },
    "mixed_remainder":{
        "support_primes":[3,5],"states":4,"truncation_degree":19,
        "first_nonzero_degree":17,"coefficient17":str(mixed[17]),
        "coefficient19":str(mixed[19]),
        "mixed_M4_leading":"5/32","mixed_M5_leading":"-25/192",
        "two_exact_calculations_match":True,
        "complete_actual_remainder_identification":"Universal support exhaustion in the proof, not omission of untested primes.",
    },
    "universal_and_asymptotic_claims_are_symbolic_proofs":True,
    "complete_first_row_at19_computed":False,
    "first_row_or_full_coefficient_negativity_claim":False,
    "range_scan":False,"remote_access":False,"lean_claim":False,
}
(HERE/"COMPONENT_ALLOCATION_RESULT.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({"status":result["status"],"J3_at9":edges["3"]["complete_repeated_component_at_3p"],
                  "J5_at15":edges["5"]["complete_repeated_component_at_3p"],
                  "K17":str(mixed[17]),"K19":str(mixed[19])}))
