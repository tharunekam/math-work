"""Verify each incremental singleton interval using the complete 937-family census."""
import csv
from math import isqrt
import json
from pathlib import Path
import sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)
here = Path(__file__).resolve().parent
report = json.loads((here / sys.argv[1]).read_text())
prev = json.loads((here / report["base"]).read_text())["totals"]
ext = report["extension"]
assert prev["maximum_digits"] == ext["after"]
with (here.parent / "all-families-100m.csv").open() as f:
    families = list(csv.DictReader(f))
assert len(families) == len({int(x["F"]) for x in families}) == 937
expected = set()
for f in families:
    F, C, L, T = (int(f[k]) for k in ("F","C","first_length","period"))
    for t in range(max(0,(ext["after"]-L)//T+1), (ext["through"]-L)//T+1):
        expected.add((F,C,t,L+t*T,T))
seen = set()
nf = nw = 0
for x in ext["rows"]:
    key = tuple(x[k] for k in ("F","C","t","length","period"))
    assert key not in seen and key in expected
    seen.add(key)
    F,C,t,L,T = key
    power = 10**L
    q, rem = divmod(10*C*power+1, F-10)
    assert rem == 0 and power//10 <= q < power
    if "prime_factor" in x:
        p = x["prime_factor"]
        assert 1 < p < q and q % p == 0 and all(p%d for d in range(2,isqrt(p)+1))
        nf += 1
    else:
        w = json.loads((here.parent / x["fermat_file"]).read_text())
        assert all(w["input"][k] == v for k,v in zip(("F","C","t","length","period"),key))
        assert w["complete"] and not w["fermat_pass"] and w["fermat_base"] == 2
        assert (q-1).bit_length() == w["bits_completed"] == w["total_bits"]
        assert pow(2,q-1,q) == int(w["residue"]) != 1
        nw += 1
assert seen == expected
assert (len(seen),nf,nw) == (ext["count"],ext["prime_factors"],ext["fermat"])
actual = dict(candidates=prev["candidates"]+len(seen), proper_factors=prev["proper_factors"]+nf,
              full_fermat_witnesses=prev["full_fermat_witnesses"]+nw, maximum_digits=ext["through"])
assert actual == report["totals"]
print(json.dumps(actual))
