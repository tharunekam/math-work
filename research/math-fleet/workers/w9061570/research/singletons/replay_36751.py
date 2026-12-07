"""Reconstruct every small-cofactor singleton quotient through 36,751 digits."""
from pathlib import Path
from math import isqrt
import csv
import json
import sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

directory = Path(__file__).resolve().parent
packet = json.loads((directory / "singleton-36751.json").read_text())
short = json.loads((directory / "short-window-fermat.json").read_text())
by_input = {(r["result"]["input"]["F"], r["result"]["input"]["t"]): r["result"] for r in short}
with (directory.parent / "all-families-100m.csv").open() as stream:
    families = [{k: int(v) for k, v in row.items()} for row in csv.DictReader(stream)]
assert len(families) == len({x["F"] for x in families}) == packet["progressions"] == 937
expected = {}
for family in families:
    f, c, initial, period = (family[k] for k in ("F", "C", "first_length", "period"))
    for t in range((packet["maximum_digits_inclusive"] - initial) // period + 1):
        expected[f, t] = (c, initial + t * period, period)
seen = set()
factors = fermat = 0
for row in packet["rows"]:
    f, c, t, length, period = (row[k] for k in ("F", "C", "t", "length", "period"))
    key = (f, t)
    assert key not in seen and expected[key] == (c, length, period)
    seen.add(key)
    power = 10**length
    q, rem = divmod(10*c*power + 1, f-10)
    assert rem == 0 and power//10 <= q < power
    if "prime_factor" in row:
        p = row["prime_factor"]
        assert 1 < p < q and q % p == 0 and all(p % d for d in range(2, isqrt(p)+1))
        factors += 1
    else:
        witness = by_input[key] if length <= 20000 else json.loads(
            (directory.parent / f"quotient-{length}-fermat.json").read_text())
        assert all(witness["input"][k] == row[k] for k in ("F", "C", "t", "length", "period"))
        assert witness["complete"] and witness["fermat_base"] == 2 and not witness["fermat_pass"]
        assert witness["bits_completed"] == witness["total_bits"] == (q-1).bit_length()
        residue = pow(2, q-1, q)
        assert residue == int(witness["residue"]) and residue != 1
        fermat += 1
assert seen == set(expected)
assert (len(seen), factors, fermat) == (242, 219, 23)
print(json.dumps(dict(candidates=len(seen), proper_prime_factors=factors,
                      fermat_witnesses=fermat, max_digits=36751)))
