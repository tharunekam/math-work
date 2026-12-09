"""Check both compatible 53-component divisors and exact multiplicative orders."""

from math import prod
from pathlib import Path
from runpy import run_path

original = run_path(str(Path(__file__).with_name("verify.py")))
check_prime = original["check_prime"]
seeds = [s["seed"] for s in original["DATA"]["samples"]]
rows = [
    (23, 22289849757, ((2, 24), (3, 3), (7, 2), (43, 1), (467, 1), (839, 1))),
    (10, 6216531615, ((2, 11), (3, 2), (5, 1), (7, 1), (19735021, 1))),
]
if not __debug__:
    raise SystemExit("Run without -O, since verification uses assertions.")
assert len(seeds) == len(rows)
for p, (k, t, factors) in zip(seeds, rows):
    check_prime(p)
    assert t % 2 == 1
    e = (2**k) * t
    m = 2 * e
    assert m == prod(r**v for r, v in factors)
    assert pow(53, e, 2*p) == 2*p-1
    assert pow(53, m, p) == 1
    for r, _ in factors:
        check_prime(r)
        assert pow(53, m//r, p) != 1
    print(f"seed {p}: 53^{e} is -1 modulo {2*p}, exact order modulo seed {m}")
