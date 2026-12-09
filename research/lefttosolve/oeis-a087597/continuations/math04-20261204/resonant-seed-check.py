"""Exact finite tests of the remaining crossed-transfer parameters; not a root proof."""
import hashlib
import importlib.util
import json
from math import isqrt
from pathlib import Path

here = Path(__file__).resolve().parent
source = here / "pell/coupled_lifts.py"
spec = importlib.util.spec_from_file_location("published_seeds", source)
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
rows, full_hits = [], []
tests = 0
for m in mod.SEEDS:
    d = mod.diff(m)
    x, y = isqrt(8*m+1), isqrt(8*d+1)
    assert x*x == 8*m+1 and y*y == 8*d+1
    z = x*y
    q = 10**len(str(m))
    for k in range(4, 17):
        u, v = 5**k, 2**(k-4)
        assert 16*u*v == 10**k
        for s in (-1, 1):
            xp, yp = 4*u*q*y+s*x, 4*v*q*x+s*y
            mp, dp = (xp*xp-1)//8, (yp*yp-1)//8
            assert mp == 2*u*u*y*y*q*q+s*u*z*q+m
            assert dp == 2*v*v*x*x*q*q+s*v*z*q+d
            actual = mod.diff(mp)
            tests += 1
            seam = (s*u*z) % 10 == int(str(m)[0])
            middle = ((s*u*z) % 100)
            middle_unit = abs(middle//10-middle%10) == (s*v*z)%10
            if seam and middle_unit:
                rows.append({"m":m,"d":d,"k":k,"sign":s,"z_mod20":z%20,
                             "full_transfer":actual==dp})
            if actual == dp:
                full_hits.append({"m":m,"d":d,"k":k,"sign":s,"q":q,
                                  "next_m":mp,"next_d":dp})
result = {"scope":"42 published OEIS seeds, k=4..16, q=10^digits(m), equal signs",
          "seed_source":"https://oeis.org/A087597",
          "seed_code_sha256":hashlib.sha256(source.read_bytes()).hexdigest(),
          "tests":tests,"seam_and_units_survivors":rows,"full_hits":full_hits,
          "full_root_solved":False,"lean_run":False}
(here / "resonant-seed-check.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({"tests":tests,"local_survivors":len(rows),"full_hits":full_hits}))
