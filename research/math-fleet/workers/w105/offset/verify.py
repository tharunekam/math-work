"""Verify the explicit representation and exclude every original offset up to the cutoff."""
import argparse
import json
from math import isqrt, prod
from pathlib import Path


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def restricted_squares(cutoff, odd_base):
    """Enumerate (2^a * odd_base^b)^2 with no residue restriction."""
    limit = isqrt(cutoff)
    result = set()
    power_two = 1
    while power_two <= limit:
        root = power_two
        while root <= limit:
            result.add(root * root)
            root *= odd_base
        power_two *= 2
    return result


def check(record):
    cutoff, h, x, y, n = (record[k] for k in ("cutoff", "h", "x", "y", "n"))
    require(all(type(v) is int and v >= 0 for v in (cutoff, h, x, y, n)), "natural-number fields")
    require(cutoff >= 2, "cutoff")
    offset = (3 ** h)**2 + 1
    require(x % 8 == 1 and y % 8 == 2, "square roots at modulus eight")
    require(offset == record["large_offset"] and offset > cutoff, "large restricted offset")
    require(n == offset + x*x + y*y and n % 8 == 7, "positive representation")

    H, K = record["H"], record["K"]
    require(H >= 1 and 9**(H-1) <= cutoff < 9**H and H <= h < 2*H, "exponent interval")
    d = 0
    while 25**(d+1) <= cutoff:
        d += 1
    require(K == 3*H*(d+1), "presieve cutoff")

    squares_mod_eight = {i*i % 8 for i in range(8)}
    norms_mod_eight = {(i+j) % 8 for i in squares_mod_eight for j in squares_mod_eight}
    squares_23 = restricted_squares(cutoff, 3)
    squares_25 = restricted_squares(cutoff, 5)
    all_offsets = {a + b for a in squares_23 for b in squares_25 if a+b <= cutoff}
    possible = {s for s in all_offsets if (n-s) % 8 in norms_mod_eight}
    require(len(possible) == record["primitive_offsets"], "count of admissible restricted offsets")

    remaining = set(possible)
    primes = set()
    singles = []
    stage = "presieve"
    for row in record["conditions"]:
        p, r = row["p"], row["residue"]
        require(type(p) is int and p >= 3 and p % 4 == 3 and p not in primes, "distinct inert primes")
        require(all(p % k for k in range(2, isqrt(p)+1)), "primality")
        require(all(t*t % p != p-1 for t in range(p)), "minus one is a quadratic nonresidue")
        primes.add(p)
        pp = p*p
        require(0 <= r < pp and n % pp == r, "CRT residue at an inert prime")
        require((r-offset) % p != 0 or (r-offset) % pp == 0, "attainable norm residue")
        if row["stage"] == "presieve":
            require(stage == "presieve" and 7 <= p <= K, "small-prime presieve")
            excluded = {s for s in remaining if (n-s) % p == 0 and (n-s) % pp}
            require(len(excluded) == row["covered"] > 0, "presieve coverage")
            remaining.difference_update(excluded)
        else:
            require(row["stage"] == "individual" and p > K, "individual witness")
            stage = "individual"
            s = row["offset"]
            require(s in remaining and (s-offset) % p and (n-s) % pp == p, "individual obstruction")
            singles.append(s)

    require(sorted(remaining) == sorted(singles) == record["presieve_survivors"], "survivor coverage")
    modulus = 8 * prod(p*p for p in primes)
    require(modulus == record["crt_modulus"] and x < modulus and y < modulus, "CRT modulus")
    # For each original exponent choice, use either the mod-eight test or a
    # direct obstruction in its actual residual, without relying on the sieve.
    for s in all_offsets:
        if (n-s) % 8 in norms_mod_eight:
            require(any((n-s) % p == 0 and (n-s) % (p*p) for p in primes), f"uncovered offset {s}")
    return {"cutoff": cutoff, "n_digits": len(str(n)), "original_offsets": len(all_offsets),
            "excluded_modulo_8": len(all_offsets)-len(possible), "excluded_presieve": len(possible)-len(singles),
            "individual": len(singles), "inert_primes": len(primes), "largest_prime": max(primes, default=None)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", nargs="?", type=Path, default=Path(__file__).with_name("example.json"))
    record = json.loads(parser.parse_args().certificate.read_text())
    print(json.dumps(check(record), sort_keys=True))
