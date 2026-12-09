#!/usr/bin/env python3
"""Independently certify the catalogue with one factorial gcd and short trial divisions."""
import argparse
from hashlib import sha256
import json
from math import gcd, isqrt, prod
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("realization", type=Path)
parser.add_argument("receipt", type=Path)
parser.add_argument("--check", action="store_true")
args = parser.parse_args()
source = args.realization.read_bytes()
data = json.loads(source)
targets = data["baseline"] + [r[0] for r in data["rows"]]
assert targets == sorted(set(targets)) and len(targets) == 305
maximum = max(targets)
cutoff = isqrt(maximum)
assert cutoff**2 <= maximum < (cutoff+1)**2
small = [p for p in targets if p <= cutoff]
large = [p for p in targets if p > cutoff]
for p in small:
    assert p >= 2 and all(p%d != 0 for d in range(2,isqrt(p)+1))
N = prod(large)

def residue(width):
    r = 1
    for lo in range(2, cutoff+1, width):
        r = r * prod(range(lo,min(lo+width,cutoff+1))) % N
    return r

R = residue(256)
assert R == residue(1024)
assert gcd(R,N) == 1
report = {"realization_sha256":sha256(source).hexdigest(),"targets":len(targets),
    "maximum":maximum,"integer_square_root":cutoff,"cutoff_square":cutoff**2,
    "next_square":(cutoff+1)**2,"small_primes_checked_by_trial":small,
    "small_trial_divisions":sum(isqrt(p)-1 for p in small),"large_count":len(large),
    "least_large_entry":large[0],"product_bits":N.bit_length(),"large_product":str(N),
    "factorial_mod_product":str(R),"gcd":gcd(R,N),"block_widths":[256,1024],
    "certificate_kind":"Python integer calculation"}
encoded = json.dumps(report,indent=2)+"\n"
if args.check:
    if args.receipt.read_text() != encoded:
        raise ValueError("factorial certificate differs")
else:
    args.receipt.write_text(encoded)
print(json.dumps({k:v for k,v in report.items() if k not in ["large_product","factorial_mod_product"]}))
print("receipt SHA-256",sha256(encoded.encode()).hexdigest())
