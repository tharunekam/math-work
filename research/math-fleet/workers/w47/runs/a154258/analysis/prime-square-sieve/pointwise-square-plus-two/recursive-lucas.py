"""Independently prove every displayed residual prime by recursive Lucas certificates."""
import gzip
import hashlib
import json
from math import isqrt, prod
from pathlib import Path
from sympy import factorint, primerange

base_dir = Path(__file__).resolve().parent
alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
pairs = "".join((base_dir / "index-pairs.txt").read_text().split())
roots = list(primerange(1732051, 2000001))
assert len(roots) == 18587 and len(pairs) == 2 * len(roots)
fib = [0, 1]
while len(fib) < 64:
    fib.append(fib[-1] + fib[-2])
values = []
for number, m in enumerate(roots):
    i, j = (alphabet.index(c) for c in pairs[2*number:2*number+2])
    assert i >= 2 and j >= 2 and (fib[i] % 2 or fib[j] % 2)
    p = m*m + 2 - fib[i] - fib[j]**2
    assert p >= 3 and p % 2 and p + fib[i] + fib[j]**2 == m*m + 2
    values.append(p)

cert = {}
leaves = set()
def certify(p):
    if p <= 97:
        assert p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))
        leaves.add(p)
        return
    if p in cert:
        return
    factors = sorted(int(q) for q, e in factorint(p - 1).items() for _ in range(e))
    assert prod(factors) == p - 1
    distinct = sorted(set(factors))
    for q in distinct:
        certify(q)
    for g in range(2, p):
        if pow(g, p-1, p) == 1 and all(pow(g, (p-1)//q, p) != 1 for q in distinct):
            cert[p] = (g, factors)
            return
    raise ValueError("No Lucas certificate for " + str(p))

for p in values:
    certify(p)
raw = "".join(" ".join(map(str, [p, g, *fac]))+"\n" for p,(g,fac) in sorted(cert.items())).encode()
packed = gzip.compress(raw, compresslevel=9, mtime=0)
(base_dir / "lucas-certificates.txt.gz").write_bytes(packed)
digest = lambda data: hashlib.sha256(data).hexdigest()
result = dict(root_count=len(roots), distinct_residual_primes=len(set(values)),
              verified_lucas_nodes=len(cert), small_prime_leaves=sorted(leaves),
              root_lower=roots[0], root_upper=roots[-1], least_residual=min(values),
              largest_residual=max(values), binary_modular_power_max_bits=max(values).bit_length(),
              source_sha256=digest(Path(__file__).read_bytes()),
              witness_indices_sha256=digest((base_dir/"index-pairs.txt").read_bytes()),
              uncompressed_bytes=len(raw), uncompressed_sha256=digest(raw),
              gzip_bytes=len(packed), gzip_sha256=digest(packed),
              method="For each node p, recursively verify the complete factorization of p-1, then check the Lucas generator by integer modular exponentiation for p-1 and (p-1)/q at every distinct prime divisor q. The leaves undergo exhaustive trial division. Fibonacci witnesses and base primality are checked independently.")
(base_dir/"lucas-receipt.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps(result))
