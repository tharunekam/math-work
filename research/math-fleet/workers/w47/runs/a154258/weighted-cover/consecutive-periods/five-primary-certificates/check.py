"""Verify the exact primitive-part factorization and each PARI certificate in pure Python."""
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from math import gcd, prod
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("the affine certificate verifier uses assertions; run without -O")
here=Path(__file__).resolve().parent
source=here.parents[2]/"index-obstructions"/"prime-plus-square"/"check_five_ecpp.py"
spec=spec_from_file_location("affine_ecpp",source)
affine=module_from_spec(spec)
spec.loader.exec_module(affine)
rows=json.loads((here/"cert-rows.json").read_text())
fields=json.loads((here/"known-fields.json").read_text())
fib=[0,1]
for _ in range(7500):
    fib.append(fib[-1]+fib[-2])

def state_modulus(k):
    return gcd(fib[k],fib[k+1]-1)

def primitive(D):
    m=state_modulus(D)
    for prime in (2,3,5):
        if D%prime: continue
        a=state_modulus(D//prime)
        while (factor:=gcd(m,a))>1: m//=factor
    return m

def strip(m, primes):
    for p in primes:
        assert m%p==0
        while m%p==0: m//=p
    return m

assert len(rows)==3 and sorted(r["D"] for r in rows)==[3750,7500,7500]
for D in (1250,2500,3750,7500):
    known=[int(r["p"]) for r in fields if r["D"]==D]
    missing=[r for r in rows if r["D"]==D]
    residual=strip(primitive(D),known)
    assert residual==prod(int(r["prime"])**r["exponent"] for r in missing)
    for r in missing:
        raw=(here/r["filename"]).read_bytes()
        assert sha256(raw).hexdigest()==r["sha256"]
        chain=json.loads(raw)
        affine.verify(int(r["prime"]),chain)
        print("AFFINE_ECPP_OK",D,len(chain),r["prime"])
    print("PERIOD_COMPLETE",D,len(known)+len(missing))
