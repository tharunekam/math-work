#!/usr/bin/env python3
"""Independent grouped arithmetic for the one declared nine-point cell."""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
import json

HERE=Path(__file__).resolve().parent
PACKET=HERE.parent
expected={
 "RAW_CUBIC_CELL_EXTENSION.md":"ed796e18e6ec71436367846eef1f1e0ee08b716e80a8737e4cbd8d222a085da0",
 "verify_raw_cubic_cell.py":"5c818399e4dd7ab7ed5b28439216d03aeb27ce5c4b3cf263fe90fbfd94039d1a",
 "RAW_CUBIC_CELL_RESULT.json":"1e32cc307e499e129a037585efb6b511a0ade8b6d43587b289558d41b8097718",
 "MANIFEST.json":"2558950e8f0018cef8f8f45ed5750873b0aae7b69a01052c3b87be963cbb7bfa",
}
for path,digest in expected.items():
 assert sha256((PACKET/path).read_bytes()).hexdigest()==digest
manifest=json.loads((PACKET/"MANIFEST.json").read_text())
for row in manifest["files"]+manifest["inputs"]:
 b=(PACKET/row["path"]).read_bytes()
 assert len(b)==row["bytes"] and sha256(b).hexdigest()==row["sha256"]

# Complete prime factorizations of every integer that occurs in the cell.
factorizations={20:[2,2,5],21:[3,7],22:[2,11],23:[23],
                24:[2,2,2,3],25:[5,5],26:[2,13]}
assert all(prod(fs)==n for n,fs in factorizations.items())
active=sorted({p for fs in factorizations.values() for p in fs if p!=2})
assert active==[3,5,7,11,13,23]
# Six permutation classes, including exactly the nine specified ordered points.
classes=[
 ((20,20,26),1,Q(7,2)*Q(1,14)),
 ((20,21,25),2,Q(7,2)*Q(1,4)*Q(1,8)),
 ((20,22,24),2,Q(1,6)*Q(1,12)*Q(1,4)),
 ((21,21,24),1,-Q(5,4)*Q(43,8)),
 ((21,22,23),2,Q(1,4)*Q(1,8)*Q(1,12)*Q(1,24)),
 ((22,22,22),1,-Q(989,12)),
]
assert sum(count for parts,count,weight in classes)==9
assert all(sum(parts)==66 and min(parts)>0 for parts,count,weight in classes)
assert all(sum(x%2==0 for x in parts)%2==1 for parts,count,weight in classes)
total=sum(Q(count)*weight/prod(parts) for parts,count,weight in classes)
assert total==-Q(93557683543,11232277056000)

# The two-prime case is separately reconstructed by its four exact classes.
two_classes=[
 ([(21,21,24)],-Q(215,32)),
 ([(20,21,25),(21,20,25),(21,22,23),(22,21,23)],Q(1,32)),
 ([(20,22,24),(22,20,24)],Q(1,4)),
 ([(20,20,26),(22,22,22)],Q(1)),
]
uniform=sum(len(parts)*weight for parts,weight in two_classes)
two_recip=sum(weight/prod(a) for parts,weight in two_classes for a in parts)
positive_mass=4*Q(1,32)+2*Q(1,4)+2
gap=Q(215,32)-positive_mass*Q(21,20)**2*Q(24,22)
assert uniform==-Q(131,32) and positive_mass==Q(21,8)
assert gap==Q(15671,4400)>0
assert two_recip==-Q(6495934777,16848415584000)
assert two_recip<=-gap/Q(21**2*24)

result={
 "status":"PASS_FIXED_NINE_POINT_ARITHMETIC",
 "bindings":expected,"all_manifest_inputs_verified":True,
 "method":"Six directly evaluated local-factor classes and four separate two-prime classes; no author checker import or execution.",
 "active_odd_primes":active,
 "classes":[{"parts":list(a),"multiplicity":m,"full_moment":str(w),
             "contribution_per_ordered_point":str(w/prod(a))} for a,m,w in classes],
 "actual_cutoff_cell":str(total),
 "actual_cell_with_prime_two":str(total/3),
 "two_prime_uniform":str(uniform),"two_prime_reciprocal":str(two_recip),
 "uniform_inverse_kernel_gap":str(gap),
 "whole_moment_or_first_row_computed":False,"range_scan":False,
 "native_execution":False,"remote_access":False,
 "universal_one_prime_CRT_and_boundary_claims":"Ordinary symbolic review recorded separately."
}
out=HERE/"TRIAGE_RAW_CUBIC_CHECK_RESULT.json"
with out.open("x") as f:f.write(json.dumps(result,indent=2)+"\n")
print(json.dumps({"status":result["status"],"actual_cell":str(total),
                  "sha256":sha256(out.read_bytes()).hexdigest()}))
