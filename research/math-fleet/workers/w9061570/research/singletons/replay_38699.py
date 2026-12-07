"""Recheck the later singleton candidates against their actual integers."""
import csv
import json
from math import isqrt
from pathlib import Path
import sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)
here = Path(__file__).resolve().parent
r = json.loads((here / "singleton-38699.json").read_text())
prior = json.loads((here / r["base_proof"]).read_text())
ext = r["extension"]
assert ext["after"] == prior["maximum_digits_inclusive"] == 36751
with (here.parent / "all-families-100m.csv").open() as f:
    families = list(csv.DictReader(f))
assert len(families) == len({int(x["F"]) for x in families}) == 937
expected = set()
for x in families:
    F,C,L,T = [int(x[k]) for k in ("F","C","first_length","period")]
    for t in range(max(0,(ext["after"] - L)//T + 1), (ext["through"] - L)//T + 1):
        expected.add((F,C,t,L+T*t,T))
inputs = [(y["F"],y["C"],y["t"],y["length"],y["period"]) for y in ext["rows"]]
assert len(set(inputs)) == len(inputs) and set(inputs) == expected

def quotient(x):
    p = 10**x["length"]
    q, rem = divmod(10*x["C"]*p+1, x["F"]-10)
    assert rem == 0 and p//10 <= q < p
    return q

def prime_factor(q, p):
    assert 1 < p < q and q%p == 0
    assert all(p%d for d in range(2,isqrt(p)+1))

for x in ext["rows"]:
    q = quotient(x)
    if "prime_factor" in x:
        prime_factor(q,x["prime_factor"])
    else:
        w = json.loads((here.parent / x["fermat_file"]).read_text())
        assert all(w["input"][k] == x[k] for k in ("F","C","t","length","period"))
        assert w["complete"] and w["fermat_base"] == 2 and not w["fermat_pass"]
        assert (q-1).bit_length() == w["total_bits"] == w["bits_completed"]
        assert pow(2,q-1,q) == int(w["residue"]) != 1

s = r["sieve"]
for period in ("independent_product_tree_30000001_to_90000000","new_product_tree_90000001_to_150000000"):
    for x in s[period]["found"]:
        prime_factor(quotient(x),x["factor"])
old = {(x["F"],x["t"],x["factor"]) for x in s["direct_prime_30000001_to_90000000"]["new_divisors"]}
new = {(x["F"],x["t"],x["factor"]) for x in s["independent_product_tree_30000001_to_90000000"]["found"]}
assert old <= new
assert len(ext["rows"]) == ext["count"] == 13
assert r["totals"] == dict(candidates=255,proper_factors=229,full_fermat_witnesses=26,maximum_digits=38699)
print(json.dumps(r["totals"]))
