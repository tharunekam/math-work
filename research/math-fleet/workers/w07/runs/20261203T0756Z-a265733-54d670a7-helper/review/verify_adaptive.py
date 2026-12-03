"""Verify emitted modulus/count values directly by integer gcd."""
from csv import DictReader
from hashlib import sha256
from json import dumps, loads
from math import gcd, prod
from pathlib import Path

here = Path(__file__).resolve().parent
table = here.parent / "finite-dev" / "adaptive-moduli.csv"
full = int(loads((here/"independent-replay.json").read_text())["sieve_251_prime_product"])
rows = list(DictReader(table.open()))
assert [int(row["n"]) for row in rows] == list(range(4,720))
checked = 0
margins = []
for row in rows:
    n, m, claim = [int(row[k]) for k in ("n","modulus","count")]
    factors = [int(s) for s in row["primes"].split()]
    assert full % m == 0 and m == prod(factors)
    rep = ((10**n - 1)//9) % m
    count = 1
    power = 1
    for i in range(n):
        for d in (0,2,3,4,5,6,7,8,9):
            count += gcd(rep + (d-1)*power, m) == 1
            checked += 1
        power = power*10 % m
    assert count == claim <= 4*n, (n, m, count, claim)
    margins.append(4*n-count)
report=dict(artifact="finite-dev/adaptive-moduli.csv", sha256=sha256(table.read_bytes()).hexdigest(),
            interval_inclusive=[4,719],lengths=len(rows),pairs_tested=checked,
            all_divide_full_primorial=True,all_coprime_counts_agree=True,all_bounds_hold=True,
            min_slack=min(margins),equalities=margins.count(0),
            method="Direct integer gcd on each replacement pair after reducing both R_n and each decimal power modulo the row modulus.")
(here/"adaptive-replay.json").write_text(dumps(report,indent=2)+"\n")
print(dumps(report,indent=2))
