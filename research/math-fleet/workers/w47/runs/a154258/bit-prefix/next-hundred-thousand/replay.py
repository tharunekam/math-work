"""Recheck every original witness using unbounded integers and exhaustive trial division."""
from math import isqrt
from pathlib import Path
import json

data = json.loads(Path(__file__).with_name("certificate.json").read_text())
primes, rows, chunks = data["prime_table"], data["shifts"], data["words"]
assert len(primes) == len(set(primes)) == 1726 and len(rows) == 379
assert min(primes) > 2 and all(p % 2 and all(p % q for q in range(3,isqrt(p)+1,2)) for p in primes)
fib = [0,1]
while fib[-1] <= data["last"]:
    fib.append(fib[-1]+fib[-2])
for h,s,t in rows:
    assert s >= 2 and t >= 2 and (fib[s] % 2 or fib[t] % 2) and h == fib[s]+fib[t]**2
assert len(chunks) == 100
used = set()
for block, words in enumerate(chunks):
    assert len(words) == 40
    for j, encoded in enumerate(words):
        word = int(encoded,16)
        for k in range(25):
            key = (word >> (20*k)) % (2**20)
            prime_idx, row_idx = divmod(key,512)
            h,s,t = rows[row_idx]
            p = primes[prime_idx]
            n = 2000001+1000*block+25*j+k
            assert p+fib[s]+fib[t]**2 == n
            used.add(p)
        assert word >> 500 == 0
assert n == 2100000 and used == set(primes)
print("Verified every actual witness for 2000001..2100000, 1726 distinct odd primes, 379 eligible coordinate rows.")
