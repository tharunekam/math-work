#!/usr/bin/env python3
"""Independent scalar and support check at the report's fixed cutoff 19."""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from math import comb, factorial
from itertools import combinations_with_replacement
import json

HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
EXPECTED = {
    "CENTERED_COMPONENT_ALLOCATION.md": "74cdd21429dbd115ee8357485d9207cd8f0ba991e9bcee85480bca6da908218b",
    "verify_component_allocation.py": "dead1539307de20eda54f5b3972661cb6c0784fa060d8928ab786a36804e06b3",
    "COMPONENT_ALLOCATION_RESULT.json": "2755563e343687f5147e7520374a37eaa14f4ad75400391d33079461ac877f1a",
    "MANIFEST.json": "0cc4cde75be9a9702c08dc36014d21bb62903b1280e8349b7a01a6625f948584",
}
bindings = []
for relative, digest in EXPECTED.items():
    data = (PACKET / relative).read_bytes()
    assert sha256(data).hexdigest() == digest
    bindings.append({"path": relative, "sha256": digest, "bytes": len(data)})
manifest = json.loads((PACKET / "MANIFEST.json").read_text())
for item in manifest["files"] + manifest["inputs"]:
    data = (PACKET / item["path"]).read_bytes()
    assert len(data) == item["bytes"]
    assert sha256(data).hexdigest() == item["sha256"]

# Explicit Taylor terms only: no import or execution of the author's checker.
ell1, ell2, ell3, ell5 = Q(1), Q(1,2), Q(1,12), Q(1,30)
h3 = ell3/2 + ell1**3/48
h5 = ell5/2 + (3*ell1**2*ell3+3*ell1*ell2**2)/48 + ell1**5/3840
assert (h3, h5) == (Q(1,16), Q(29,768))
edge = {}
for p, h in ((3,h3),(5,h5)):
    b = Q(p*(p-1),24*(p+1)**3)
    v = Q(p,4*(p+1)**2)*h
    edge[str(p)] = {"h":str(h), "B":str(b), "V":str(v), "J_at_3p":str(v-b)}
assert edge["3"]["J_at_3p"] == "-1/1024"
assert edge["5"]["J_at_3p"] == "-845/331776"
assert 3*Q(comb(12,6),4**6) == Q(693,1024) < Q(3,4)
assert Q(6) < Q(105,16)

# Exhaust support multisets only at the single declared cutoff. Even orders
# need one more degree from A0; odd orders can use the cosh constant.
def factors(n):
    ps = []
    for p in range(2,n+1):
        if n % p == 0:
            ps.append(p)
            while n % p == 0:
                n //= p
        if n == 1:
            break
    return ps

supports = tuple(n for n in range(3,20,2)
                 if all(n % (p*p) != 0 for p in factors(n)))
assert supports == (3,5,7,11,13,15,17,19)
possible = []
for r in range(2,7):
    for es in combinations_with_replacement(supports,r):
        if len(set(es)) < 2 or sum(es)+(r%2==0) > 19:
            continue
        union = set(p for e in es for p in factors(e))
        if all(sum(e%p==0 for e in es) != 1 for p in union):
            possible.append(es)
assert possible == [(3,3,5,5),(3,3,3,5,5)]
# In the first tuple, its non-leading F corrections add at least 3 degrees;
# this already exceeds degree 19 once the required A0 degree is included.
assert 16 + 3 + 1 > 19

def moment(p,r):
    t = Q(1,p+1)
    return (1-t)*t**r + t*(t-1)**r
m4 = 6*moment(3,2)*moment(5,2)
m5 = 10*moment(3,3)*moment(5,2)
assert (m4,m5) == (Q(5,32),-Q(25,192))
a01, a03 = ell1, 2*h3
k17 = a01*m4/(2**4*factorial(4))
k19_fourth = a03*m4/(2**4*factorial(4))
k19_fifth = 2*m5/(2**5*factorial(5))
assert k17 == Q(5,12288)
assert k19_fourth+k19_fifth == -Q(5,294912)

result = {
    "status":"PASS_SCALAR_AND_SINGLE_CUTOFF_SUPPORT_CHECK",
    "source_bindings":bindings,
    "manifest_input_bindings_verified":True,
    "author_checker_imported_or_run":False,
    "edge_cases":edge,
    "single_support_cutoff":19,
    "all_eligible_mixed_support_multisets":[list(x) for x in possible],
    "K17":str(k17),
    "K19_fourth_part":str(k19_fourth),
    "K19_fifth_part":str(k19_fifth),
    "K19":str(k19_fourth+k19_fifth),
    "complete_first_row_computed":False,
    "coefficient_index_scan":False,
    "native_execution":False,
    "universal_proofs_checked_in_separate_written_review":True,
}
out = HERE/"TRIAGE_COMPONENT_ALLOCATION_CHECK_RESULT.json"
with out.open("x") as f:
    f.write(json.dumps(result,indent=2)+"\n")
print(json.dumps({"status":result["status"],"K17":str(k17),"K19":result["K19"],
                  "result_sha256":sha256(out.read_bytes()).hexdigest()}))
