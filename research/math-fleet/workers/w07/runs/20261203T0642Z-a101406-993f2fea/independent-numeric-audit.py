"""Numerically verify the Gaussian rows using only Python integer arithmetic."""
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
from time import monotonic
import json
import sys

def gaussian_power(a, b, exponent, modulus):
    """Left-to-right binary exponentiation in (Z/modulus Z)[i]."""
    s, t = 1, 0
    for bit in bin(exponent)[2:]:
        s, t = (s*s - t*t) % modulus, (2*s*t) % modulus
        if bit == "1":
            s, t = (s*a - t*b) % modulus, (s*b + t*a) % modulus
    return s, t

def audit(witness_path):
    started = monotonic()
    source = witness_path.read_bytes()
    rows = json.loads(source)
    assert sorted(z["n"] for z in rows) == list(range(1, 101))
    largest = (0, 0, 0)
    least_x = None
    for row in rows:
        n, k = row["n"], row["k"]
        a, b = int(row["re"]), int(row["im"])
        x = k**n
        N = x*(x-1)-1
        assert k >= 2 and all(k % p for p in range(2, isqrt(k)+1))
        assert x >= 3 and N > 1 and N % 2 == 1
        assert (a*a + b*b) % N == 1
        e = x//k
        assert e*k == x and e == k**(n-1)
        u, v = gaussian_power(a, b, e, N)
        assert gaussian_power(u, v, k, N) == (1, 0)
        assert gcd(u-1, N) == 1 and gcd(v, N) == 1
        norm_delta = ((u-1)**2 + v*v) % N
        assert gcd(norm_delta, N) == 1
        largest = max(largest, (x.bit_length(), n, k))
        least_x = x if least_x is None else min(x, least_x)
        if n == 1:
            first = dict(k=k, x=x, N=N, a=a, b=b, lower_exponent=e,
                         lower_real=u, lower_imaginary=v, delta_norm=norm_delta)
    return dict(status="all numerical certificate conditions passed",
                scope="independent integer computation; no Lean checker verdict",
                command="python3 " + str(Path(__file__).name) + " " + witness_path.name,
                elapsed_seconds=round(monotonic()-started, 6),
                input_sha256=sha256(source).hexdigest(),
                verifier_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                lower_exponent_formula="k^n / k", full_exponent_formula="k^n",
                count=len(rows), n_range=[1, 100], least_x=least_x,
                largest_x=dict(bits=largest[0], n=largest[1], k=largest[2]),
                n_one=first)

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled to verify certificates.")
    print(json.dumps(audit(Path(sys.argv[1])), indent=2))
