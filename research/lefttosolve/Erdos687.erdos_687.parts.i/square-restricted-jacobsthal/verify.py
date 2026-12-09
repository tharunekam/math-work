"""Verify square-start lower witnesses, ordinary maximum obstructions and upper searches."""
import json
from math import gcd, isqrt, prod
from pathlib import Path
import sys

DIR = Path(__file__).resolve().parent


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def main():
    results = json.loads((DIR / "square-ranks.json").read_text())
    ordinary = json.loads((DIR / "ordinary-starts.json").read_text())
    for item in results:
        k, bound = item["rank"], item["H_square"]
        s, n = int(item["start_root"]), int(item["modulus"])
        rows = item["rows"]
        primes = [p for p, _, _ in rows]
        assert len(set(primes)) == k == len(primes)
        assert all(prime(p) for p in primes) and n == prod(primes)
        assert all(s % p == u and (u*u + r) % p == 0 for p, r, u in rows)
        actual = [t for t in range(1, bound+1) if gcd(s*s+t, n) == 1]
        assert actual == [bound], (k, actual)
    # A cylinder permits a square starting point exactly when every one of its
    # fixed CRT classes is a quadratic residue, zero included.
    count = compatible = 0
    for k0, classes in ordinary.items():
        k = int(k0)
        ok = []
        for fixed in classes:
            assert len(set(p for p, _ in fixed)) == len(fixed)
            assert all(prime(p) and 0 <= r < p for p, r in fixed)
            ok.append(all(any(s*s % p == r for s in range(p)) for p,r in fixed))
        assert (sum(ok) > 0) == (k <= 4), (k, ok)
        count += len(classes)
        compatible += sum(ok)
    assert len(ordinary) == 42 and count == 296 and compatible == 3
    if "--upper-input" in sys.argv:
        for x in results:
            print(x["rank"], x["H_square"])
    else:
        print(f"{len(results)} exact lower witnesses, {count} CRT start classes, {compatible} square-compatible")


if __name__ == "__main__":
    main()
