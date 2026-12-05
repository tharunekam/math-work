"""Check all factor and integral-independence certificates using only Python's standard library."""
import json
from collections import Counter
from math import isqrt, prod
from pathlib import Path

def main():
    doc = json.loads(Path(__file__).with_name("peak-100000004202714.json").read_text())
    n = doc["n"]
    assert n == 100000004202714
    fib = [0, 1]
    while fib[-1] < n:
        fib.append(fib[-1] + fib[-2])
    shifts = {
        s + t*t for s in fib[2:] for t in fib[2:]
        if (s % 2 or t % 2) and n - s - t*t >= 3 and (n - s - t*t) % 2
    }
    rows = doc["rows"]
    assert [row[0] for row in rows] == sorted(shifts)
    cutoff = isqrt(n)
    sieve = bytearray(b"\x01") * (cutoff + 1)
    sieve[:2] = b"\x00\x00"
    for p in range(2, isqrt(cutoff) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((cutoff - p*p)//p + 1)
    trial = [i for i in range(2, cutoff + 1) if sieve[i]]
    def prime(p):
        if p <= cutoff:
            return p >= 2 and bool(sieve[p])
        for d in trial:
            if d*d > p:
                break
            if p % d == 0:
                return False
        return True
    support = []
    for shift, s, t, factors in rows:
        assert 2 <= s < len(fib) and 2 <= t < len(fib)
        assert fib[s] + fib[t]**2 == shift and (fib[s] % 2 or fib[t] % 2)
        assert factors and all(p >= 3 and e >= 1 for p, e in factors)
        assert [p for p, _ in factors] == sorted({p for p, _ in factors})
        assert prod(p**e for p, e in factors) == n - shift
        support.append(dict(factors))
    labels = set().union(*support)
    assert len(labels) == 1638 and all(prime(p) for p in labels)
    primes = [i for i, factors in enumerate(support) if sum(factors.values()) == 1]
    assert len(rows) == 978 and len(primes) == 33 and primes[0] == 292
    assert rows[primes[0]][:3] == [49289803, 33, 20]
    live = set(range(len(rows)))
    used = set()
    rounds = doc["pivot_rounds"]
    assert [len(rd) for rd in rounds] == [976, 2]
    for rd in rounds:
        degrees = Counter(p for i in live for p in support[i])
        marked = set()
        for i, p, e in rd:
            assert i in live and i not in marked and p not in used
            assert e == support[i][p] == degrees[p] == 1
            marked.add(i)
            used.add(p)
        live -= marked
    assert not live and len(used) == 978
    pre = support[:primes[0]]
    counts = Counter(p for factors in pre for p in factors)
    largest = sorted((max(factors) for factors in pre), reverse=True)
    assert all(factors[max(factors)] == counts[max(factors)] == 1 for factors in pre)
    assert [largest[k-1] for k in (36,100,150,200,250,275,280,285,290,292)] == [
        1333333300339,2081208853,117252131,7001663,616997,89597,47441,21319,12713,5503
    ]
    print("978 eligible shifts, 1638 distinct prime factors, 33 prime residuals")
    print("976 + 2 unit pivots, determinant 1 after consistent ordering")
    print("292/292 private largest prime factors below the first prime witness")
    print("least prime shift 49289803, prime 99999954912911, Fibonacci indices (33, 20)")

if __name__ == "__main__":
    main()
