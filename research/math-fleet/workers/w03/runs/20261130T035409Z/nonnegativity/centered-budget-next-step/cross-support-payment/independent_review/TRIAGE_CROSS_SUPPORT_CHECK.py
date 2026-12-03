#!/usr/bin/env python3
"""Independent closed rational checks for the declared donor constants only."""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import json

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
bindings = {
    "CROSS_SUPPORT_CUBIC_PAYMENT.md":"3b6dbd466e1e92d30da83fdafdd9350ac7cb1190bfef557a706ea05f51ea2c1c",
    "verify_cross_support_payment.py":"2c4e513481fd16b509a34e5625181c8f2b0401026174678436f919def4a4a76f",
    "CROSS_SUPPORT_PAYMENT_RESULT.json":"f13377870307696819b5396608dcf139b1c9f3afb0d809d97181df73739471ef",
    "MANIFEST.json":"c4935cc78115c1f0b8d9dfb828fb80f2b69bc628de108f15c4d5c5acc75a97f3",
}
for path, digest in bindings.items():
    assert sha256((PACKET/path).read_bytes()).hexdigest() == digest
manifest = json.loads((PACKET/"MANIFEST.json").read_text())
for entry in manifest["files"] + manifest["inputs"]:
    b = (PACKET/entry["path"]).read_bytes()
    assert len(b) == entry["bytes"]
    assert sha256(b).hexdigest() == entry["sha256"]

# Enumerated ordered pairs are algebraic constants, not coefficient scans.
s2 = Q(1)
s4 = 2*Q(1,3)*Q(1,4) + Q(1,4)
s8 = 2*Q(1,7)*Q(1,8) + 2*Q(1,12)*Q(1,4) \
     + 2*Q(1,15)*Q(1,4)*Q(1,6) + Q(1,16)
assert (s2,s4,s8) == (Q(1),Q(5,12),Q(733,5040))
criteria = {
    "K2_two_prime_minimum":2*s2*(Q(5,6)*Q(7,8))**2,
    "K4_one_prime_minimum":4*s4*Q(5,6)**2,
    "K4_two_primes_without5":4*s4*(Q(7,8)*Q(11,12))**2,
    "K4_with5_other_at_least17":4*s4*(Q(5,6)*Q(17,18))**2,
    "K8_prime_at_least13":8*s8*Q(13,14)**2,
    "K8_prime7_endpoints":8*Q(2,7)*Q(7,8)**2,
}
assert all(x>1 for x in criteria.values())
assert criteria["K8_prime_at_least13"] == Q(123877,123480)
assert (4*55+1)%3 != 0
assert (4*65+1)//3 == 3*29

# Direct F-support coefficients at the sole exception, not the S_K formula.
f35 = {35:Q(1,48*35),70:Q(1,48*70),105:Q(1,192*105)}
donor35 = Q(35**3,8)*(2*f35[35]*f35[105]+f35[70]**2)
f7 = {28:Q(1,8*28),112:Q(1,8*112)}
donor7 = Q(7**3,8)*2*f7[28]*f7[112]
p=47
raw_third = Q(p,p+1)*p**3 + Q(1,p+1)*(-p*p)**3
loss = -raw_third*Q(1,p*(p+1))**3/24
assert donor35 == Q(175,221184)
assert donor7 == Q(7,16384)
assert loss == Q(1081,1327104)
surplus = donor35+donor7-loss
assert surplus == Q(67,165888)>0
labels = [(35,1,35,105),(35,1,70,70),(35,1,105,35),
          (7,1,28,112),(7,1,112,28)]
assert len(set(labels)) == len(labels)
assert all(h+k+l == 141 for e,h,k,l in labels)

result = {
    "status":"PASS_TARGETED_INDEPENDENT_RATIONAL_CHECK",
    "source_bindings":bindings,
    "all_manifest_inputs_verified":True,
    "S2":str(s2),"S4":str(s4),"S8":str(s8),
    "uniform_criterion_lower_bounds":{k:str(v) for k,v in criteria.items()},
    "source47":{"donor35":str(donor35),"donor7":str(donor7),
                "leading_cubic_loss":str(loss),"strict_surplus":str(surplus),
                "distinct_labelled_variance_terms":[list(x) for x in labels]},
    "method":"Closed ordered-pair constants and direct F coefficients plus an exact two-state third moment.",
    "author_checker_imported_or_run":False,
    "whole_first_row_computed":False,"coefficient_index_scan":False,
    "native_verification":False,"remote_access":False,
    "universal_criterion_and_disjointness":"Symbolically reviewed separately."
}
out=HERE/"TRIAGE_CROSS_SUPPORT_CHECK_RESULT.json"
with out.open("x") as f:
    f.write(json.dumps(result,indent=2)+"\n")
print(json.dumps({"status":result["status"],"surplus":str(surplus),
                  "sha256":sha256(out.read_bytes()).hexdigest()}))
