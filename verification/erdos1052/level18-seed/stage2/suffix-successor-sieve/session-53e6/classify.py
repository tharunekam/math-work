"""Independent finite successor-sieve replay for Erdős 1052, level 18."""
from functools import cache
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json

LIMIT = 5000


def factors(n):
    """Factor n exactly by repeated trial division."""
    result = {}
    d = 2
    while d <= isqrt(n):
        while n % d == 0:
            n //= d
            result[d] = result.get(d, 0) + 1
        d = 3 if d == 2 else d + 2
    if n > 1:
        result[n] = 1
    return result


@cache
def exclusion(p):
    # This function applies only to ordinary prime candidates.
    if p in (3, 5):
        return ("already_supplied", p)
    for d, power in factors(p + 1).items():
        if d in (2, 53):
            continue
        if power >= 2:
            return ("square_in_successor", d)
        if exclusion(d):
            return ("excluded_child", d)
    return None


def row_allows(c, prime_set):
    if c % 12 != 1:
        return False
    for p, power in factors(c).items():
        if p in prime_set and (p == 53 or power > 1 or exclusion(p)):
            return False
    return True


def main():
    primes = {p for p in range(2, LIMIT + 1) if factors(p) == {p: 1}}
    survivors = sorted(p for p in primes - {2, 53} if not exclusion(p))
    forbidden = sorted(primes - set(survivors) - {2})
    accepted = [c for c in range(1029, LIMIT + 1) if row_allows(c, primes)]
    reason_counts = {}
    for p in forbidden:
        reason = "valuation_prime" if p == 53 else exclusion(p)[0]
        reason_counts[reason] = reason_counts.get(reason, 0) + 1
    return {
        "limit": LIMIT,
        "prime_count": len(primes),
        "forbidden_count_including_3_5_53": len(forbidden),
        "reason_counts_using_smallest_offending_child_first": reason_counts,
        "allowed_ordinary_count": len(survivors),
        "allowed_ordinary_primes": survivors,
        "admissible_residuals_1029_to_5000": accepted,
        "minimum_1029": min(accepted),
        "minimum_2509": min(c for c in accepted if c >= 2509),
        "counts_forbidden_list_sha256": sha256((",".join(map(str, forbidden))+"\n").encode()).hexdigest(),
        "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
    }


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))
