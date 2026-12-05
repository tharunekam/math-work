"""Reconstruct each original integer, index pair, and prime residual independently."""
import hashlib
import pathlib
import sys

start, count = map(int, sys.argv[1:3])
file = pathlib.Path(sys.argv[3])
residue = 3109993802059079597369987
modulus = 5246726770511988169187010
fib = [0, 1]
while fib[-1] <= residue + (start + count) * modulus:
    fib.append(fib[-2] + fib[-1])
digest = hashlib.sha256()
seen = 0
with file.open("rb") as reader:
    for raw in reader:
        index, n, s, t, prime = map(int, raw.split())
        assert index == start + seen and n == residue + index * modulus
        assert 2 <= s < len(fib) and 2 <= t < len(fib)
        assert (fib[s] | fib[t]) % 2 == 1 and prime % 2 == 1 and prime > 2
        assert prime + fib[s] + fib[t] ** 2 == n
        digest.update(raw)
        seen += 1
assert seen == count
print(f"verified {count} original input and index identities, first k={start}; sha256={digest.hexdigest()}")
