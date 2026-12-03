#!/usr/bin/env python3
"""One nine-composition cell, with local and literal-state expectations."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product
from math import isqrt, prod
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
INPUTS = {
    "../../first-row-budget-continuation/FIRST_ROW_CENTERED_BUDGET.md":
        "aef1dc9d6b607f1d90a22b4c23a2a427e8a2fe1a5bdafc11560f0df63407c2dd",
    "../../first-row-budget-continuation/MANIFEST.json":
        "43b22f467b807bb8f5341146f5d2d45796256a0cc6464ad4186ed870a6efd095",
    "../../first-row-budget-continuation/independent_review/INTEGRALITY_CENTERED_BUDGET_REVIEW.json":
        "c77c76372cbc3ff6ca96e22b49351cc67e1bbcf09d3d08f614638ed415bb1bdb",
}
for path, expected in INPUTS.items():
    assert sha256((HERE/path).read_bytes()).hexdigest() == expected


def prime(p):
    return p >= 2 and all(p%d for d in range(2,isqrt(p)+1))


def j(p,t):
    return Q(p+(1-p)**t,p+1)


n = 66
cutoff = tuple(p for p in range(3,n+1,2) if prime(p))
triples = {(u,v):(21+u,21+v,24-u-v)
           for u,v in product((-1,0,1),repeat=2)}
active = tuple(p for p in cutoff
               if any(x%p==0 for a in triples.values() for x in a))
assert active == (3,5,7,11,13,23)
assert len(cutoff) == 17

rows=[]; total=Q(0); two=Q(0); uniform=Q(0)
two_weights={}
for offset,a in triples.items():
    assert min(a)>0 and sum(a)==n
    local = prod(j(p,sum(x%p==0 for x in a)) for p in cutoff)
    literal = Q(0)
    for mask in product((0,1),repeat=len(active)):
        probability = prod(Q(1 if bit else p,p+1)
                           for p,bit in zip(active,mask))
        ys = [prod(1-p*bit for p,bit in zip(active,mask) if x%p==0)
              for x in a]
        literal += probability*prod(ys)
    assert literal == local
    assert j(2,sum(x%2==0 for x in a)) == Q(1,3)
    two_weight = prod(j(p,sum(x%p==0 for x in a)) for p in (3,7))
    assert sum(x%7==0 for x in a) <= 2
    two_weights[offset] = two_weight
    term = local/prod(a)
    total += term
    two += two_weight/prod(a)
    uniform += two_weight
    rows.append({"offset":list(offset),"parts":list(a),
                 "full_moment":str(local),"full_contribution":str(term),
                 "literal_state_expectation_matches":True})

assert total == -Q(93557683543,11232277056000)
assert two == -Q(6495934777,16848415584000)
assert uniform == -Q(131,32)
assert two_weights[(0,0)] == -Q(215,32)
assert sum(w for w in two_weights.values() if w>0) == Q(21,8)
for (u,v),w in two_weights.items():
    assert two_weights[(-u,-v)] == w
gap = Q(215,32)-Q(21,8)*Q(21,20)**2*Q(24,22)
assert gap == Q(15671,4400)>0
assert two <= -gap/Q(21**2*24)

result={
    "status":"PASS_TARGETED_EXACT_CHECKS",
    "repository":"tharunekam/open-math-agents",
    "input_bindings":[{"path":p,"sha256":h} for p,h in INPUTS.items()],
    "degree":66,"compositions_checked":9,
    "odd_cutoff_prime_count":len(cutoff),"active_odd_primes":list(active),
    "literal_states_per_composition":64,"rows":rows,
    "full_cutoff_cell_sum":str(total),
    "full_cutoff_cell_with_prime2":str(total/3),
    "two_prime_reciprocal_cell":str(two),
    "two_prime_uniform_cell":str(uniform),
    "two_prime_positive_weight_total":"21/8",
    "inverse_kernel_bound_gap":str(gap),
    "infinite_family_and_CRT_claims":"Symbolic proofs, not a numerical inference.",
    "complete_raw_cubic_computed":False,
    "complete_first_row_or_catalogue_sign_claim":False,
    "range_scan":False,"native_verification":False,"remote_access":False,
}
(HERE/"RAW_CUBIC_CELL_RESULT.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({"status":result["status"],"actual_cell":str(total),
                  "two_prime_cell":str(two),"bound_gap":str(gap)}))
