"""Check all Cunningham factors and enumerate positive quartic candidates for 8 | k."""

from collections import Counter
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import json


HERE = Path(__file__).resolve().parent


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def trial_prime(n):
    return 2 <= n < 100_000_000 and all(n % d for d in range(2, isqrt(n) + 1))


def curve_step(row, expected):
    raw_n, raw_t, raw_s, raw_a, point = row
    n, t, s, a = map(int, (raw_n, raw_t, raw_s, raw_a))
    x, y = map(int, point)
    require(n == expected and n > 3 and gcd(n, 6) == 1 and s > 0, "ECPP header")
    q, rem = divmod(n + 1 - t, s)
    require(rem == 0 and 1 < q < n, "invalid order descent")
    bound = q*q + 6*q + 1 - n
    require(bound > 0 and bound*bound > 16*q*(q+1)**2, "Hasse inequality")
    b = (y*y - x*x*x - a*x) % n
    require(gcd(4*a**3 + 27*b*b, n) == 1, "singular curve")

    def add(p, r):
        if p is None:
            return r
        if r is None:
            return p
        x1, y1 = p
        x2, y2 = r
        if x1 == x2:
            if (y1 + y2) % n == 0:
                return None
            require(y1 == y2, "incompatible equal-x branches")
            slope = (3*x1*x1 + a) * pow(2*y1, -1, n)
        else:
            slope = (y2-y1) * pow(x2-x1, -1, n)
        x3 = (slope*slope - x1 - x2) % n
        return x3, (slope*(x1-x3) - y1) % n

    def mul(p, scalar):
        result = None
        for bit in bin(scalar)[2:]:
            result = add(result, result)
            if bit == "1":
                result = add(result, p)
        return result

    scaled = mul((x % n, y % n), s)
    require(scaled is not None and mul(scaled, q) is None, "point order")
    return q


certificates = json.loads((HERE / "prime-certificates.json").read_text())


@cache
def check_prime(n):
    entry = certificates[str(n)]
    if entry.get("trial") is True:
        require(trial_prime(n), "trial primality")
    elif "ecpp" in entry:
        child = n
        for row in entry["ecpp"]:
            child = curve_step(row, child)
        require(trial_prime(child), "uncertified ECPP leaf")
    else:
        known = 1
        seen = set()
        for raw_q, exponent, raw_witness in entry["pocklington"]:
            q, a = int(raw_q), int(raw_witness)
            require(1 < q < n and q not in seen and exponent > 0, "Pocklington data")
            check_prime(q)
            seen.add(q)
            known *= q**exponent
            require(pow(a, n-1, n) == 1, "Fermat witness")
            require(gcd(pow(a, (n-1)//q, n)-1, n) == 1, "primitive component")
        require((n-1) % known == 0 and known**2 > n, "Pocklington bound")
    return True


def check_layers():
    data = json.loads((HERE / "factors.json").read_text())
    require(set(map(int, data)) == {2**j for j in range(10)}, "missing layer")
    total = Counter({2: 1})  # 3^1 - 1
    snapshots = {}
    for d in sorted(map(int, data)):
        factors = list(map(int, data[str(d)]))
        require(all(check_prime(p) for p in factors), "factor primality")
        require(prod(factors) == 3**d+1, "primitive layer product")
        total.update(factors)
        require(prod(p**e for p, e in total.items()) == 3**(2*d)-1, "full product")
        if d in (128, 256, 512):
            snapshots[2*d] = total.copy()
    return snapshots


def enumerate_divisors(factorization):
    # For an odd p dividing k^4+1, ord_p(k)=8. For 8|k, the whole divisor is odd.
    powers = sorted((p, e) for p, e in factorization.items() if p % 8 == 1)
    residue_counts = {1: 0, 4097: 0}
    positive_hits = []
    enumerated = 0

    def visit(i, d):
        nonlocal enumerated
        if i == len(powers):
            enumerated += 1
            residue = d % 65536
            if residue in residue_counts:
                residue_counts[residue] += 1
                k = isqrt(isqrt(d-1))
                if k > 0 and k**4 == d-1:
                    positive_hits.append({"k": str(k), "N": str(d)})
            return
        p, e = powers[i]
        for _ in range(e+1):
            visit(i+1, d)
            d *= p

    visit(0, 1)
    require(enumerated == prod(e+1 for _, e in powers), "divisor enumeration")
    return {
        "eligible_primes": len(powers),
        "eligible_divisors": enumerated,
        "counts_mod_65536_including_one": residue_counts,
        "positive_fourth_power_plus_one": positive_hits,
    }


def main():
    snapshots = check_layers()
    print(json.dumps({
        "checked_terminal_prime_factors": len(snapshots[1024]),
        "coverage": {d: enumerate_divisors(factors) for d, factors in snapshots.items()},
    }, indent=2))


if __name__ == "__main__":
    main()
