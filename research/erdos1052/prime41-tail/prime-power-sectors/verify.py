"""Exact finite checks for the Aurifeuillean prime-power sector argument.

This program tests the local arithmetic identities, squarefree disjointness
examples, and the four-anchor minimization. Its finite integer checks do not
establish the unbounded forest hypotheses or the uniform exponent bound.
"""
from collections import Counter
from itertools import combinations
import json
from math import comb, gcd, isqrt, prod


SHIFTED_MINIMUM = 806_816
UNSHIFTED_MINIMUM = 1_047_649
ANCHORS = (3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191)


def require(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def factor(n, sign):
    require(n > 0 and n % 2 == 1 and sign in (-1, 1), "invalid signed index")
    return (1 << n) + sign * (1 << ((n + 1) // 2)) + 1


def initial_sectors(p):
    result = {}
    for sign in (-1, 1):
        raw = factor(p, sign)
        contains_five = sign == (1 if p % 8 == 1 else -1)
        scalar = 5 if contains_five else 1
        result[sign], rem = divmod(raw, scalar)
        require(rem == 0 and result[sign] % 5 != 0, "incorrect initial factor of five")
    require(gcd(*result.values()) == 1, "initial factors share a prime")
    require(prod(result.values()) * 5 == (1 << (2 * p)) + 1, "initial factorization")
    return result


def quotient_layer(p, exponent, eligible):
    """Compare both signed quotients to their unperturbed power of two."""
    require(prime(p) and p % 8 in (1, 3) and exponent >= 2, "invalid prime-power test")
    m = p ** (exponent - 1)
    n = p * m
    scale = 1 << (n - m)
    t = 1 << ((m - 1) // 2)
    switch = 1 if p % 8 == 1 else -1
    quotients = {}
    for source_sign in (-1, 1):
        new_sign = source_sign * switch
        quotient, remainder = divmod(factor(n, new_sign), factor(m, source_sign))
        require(remainder == 0, "nonintegral sign-selected quotient")
        require(quotient > 1 and quotient % 2 and quotient % 5, "trivial or unstripped quotient")
        require((t - 1) * scale < t * quotient < (t + 2) * scale, "normalized local window")
        if source_sign == -1:
            require(quotient > scale, "positive normalized excess was lost")
        else:
            require(quotient < scale, "companion normalized deficit was lost")
        if eligible:
            require(p >= 1523 and m >= 1523, "inadmissible original exponent")
            require((quotient << 761) > ((1 << 761) - 1) * scale, "Euler lower window")
            # At an unanchored forest E*E(K)<2. Check C*2/E(K)<100006/100000.
            require(200_000 * quotient * prod(ANCHORS) <
                    100_006 * scale * prod(q + 1 for q in ANCHORS), "Euler upper window")
        quotients[source_sign] = quotient
    require(prod(quotients.values()) * ((1 << (2*m)) + 1) == (1 << (2*n)) + 1,
            "product of quotients differs from unsigned layer")
    if not eligible:
        require(gcd(*quotients.values()) == 1, "signed layer factors share a divisor")
    return quotients


def exact_prime_factors(n):
    """Trial division for the small, deliberately bounded squarefree witnesses."""
    factors = []
    d = 3
    while d*d <= n:
        while n % d == 0:
            factors.append(d)
            n //= d
        d += 2
    if n > 1:
        factors.append(n)
    return factors


def check_shared_support(powers):
    """Verify each signed sector lies in the same reduced supplier numerator."""
    u = prod(p**e for p, e in powers)
    binary = (1 << (2*u)) + 1
    reduced, rem = divmod(binary, 5)
    require(rem == 0 and reduced % 5 != 0, "violated stripped-five property")
    sectors = []
    for p, e in powers:
        sectors.extend(initial_sectors(p).values())
        for layer in range(2, e + 1):
            sectors.extend(quotient_layer(p, layer, False).values())
    pairs = 0
    for g, h in combinations(sectors, 2):
        require(gcd(g, h) == 1, "sectors intersect")
        pairs += 1
    require(reduced % prod(sectors) == 0, "joint sector product not in supplier")
    require(len(sectors) == 2 * sum(e for _, e in powers), "lost a signed sector")
    certified = None
    if u <= 27:
        factors = exact_prime_factors(binary)
        require(prod(factors) == binary and all(prime(q) for q in factors),
                "factorization witness is incomplete")
        certified = len(factors) == len(set(factors))
        if certified:
            support_counts = Counter(q for q in factors if q != 5 for g in sectors if g % q == 0)
            require(all(count == 1 for count in support_counts.values()),
                    "a squarefree supplier prime was assigned twice")
    return {"u": u, "omega": len(powers), "big_omega": sum(e for _, e in powers),
            "sectors": len(sectors), "pairwise_gcd_checks": pairs,
            "binary_squarefree_by_trial_factorization": certified}


def direct_anchor_min(k, w):
    """Enumerate every possible sector-type allocation of the four anchors."""
    minima = []
    masks = 0
    for high in range(min(4, w) + 1):
        for low in range(min(4-high, k) + 1):
            for unknown in range(min(4-high-low, w-k) + 1):
                minima.append(UNSHIFTED_MINIMUM*(w-high) + SHIFTED_MINIMUM*(k-low))
                masks += comb(w, high) * comb(k, low) * comb(w-k, unknown)
    closed = (SHIFTED_MINIMUM * max(0, w+k-4)
              + (UNSHIFTED_MINIMUM-SHIFTED_MINIMUM) * max(0, w-4))
    require(min(minima) == closed, "four-anchor formula is not the minimum")
    require(masks == sum(comb(2*w, j) for j in range(min(2*w, 4)+1)),
            "anchor type allocations miss a subset")
    return closed, masks


def main():
    small_cases = []
    for p in range(3, 140):
        if not prime(p) or p % 8 not in (1, 3):
            continue
        initial_sectors(p)
        n = p*p
        e = 2
        while n <= 12_000:
            quotient_layer(p, e, False)
            small_cases.append((p, e))
            n *= p
            e += 1

    large_primes = []
    for residue in (1, 3):
        large_primes.extend([p for p in range(1523, 1720) if p % 8 == residue and prime(p)][:3])
    for p in large_primes:
        initial_sectors(p)
        quotient_layer(p, 2, True)

    suites = [[(3, 1)], [(3, 2)], [(3, 3)], [(17, 1)], [(19, 1)],
              [(3, 2), (17, 1)], [(3, 3), (19, 1)], [(17, 2), (3, 2)],
              [(3, 1), (17, 1), (19, 1)], [(3, 3), (17, 1), (19, 1)]]
    support = [check_shared_support(case) for case in suites]
    require(any(v["binary_squarefree_by_trial_factorization"] for v in support),
            "no positive squarefree controls")
    profiles = 0
    masks = 0
    examples = []
    for w in range(1, 21):
        for k in range(1, w+1):
            penalty, count = direct_anchor_min(k, w)
            profiles += 1
            masks += count
            if w <= 6 and k in (1, 2, w):
                examples.append({"omega": k, "big_omega": w,
                                 "anchored_minimum": penalty,
                                 "combined_D_lower": max(674, 5*k, penalty)})

    return {"scope": "finite arithmetic tests and exact anchor minimization",
            "eligible_prime_squares": sorted(large_primes),
            "maximum_checked_index": max(large_primes)**2,
            "eligible_quotients": 2*len(large_primes),
            "small_prime_power_layers": [list(v) for v in small_cases],
            "small_layer_count": len(small_cases),
            "support_tests": support, "anchor_profiles": profiles,
            "anchor_subsets_represented": masks, "anchor_examples": examples,
            "forest_hypotheses": "conditional on the prior repeated-41 forest structure",
            "registered_uniform_bound": "open"}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))
