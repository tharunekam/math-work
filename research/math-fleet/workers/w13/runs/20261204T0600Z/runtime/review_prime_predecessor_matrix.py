"""Replay the prime-predecessor certificate with ordinary 2-by-2 matrices."""

from hashlib import sha256
from itertools import product
import json
from math import gcd, isqrt, prod
from pathlib import Path


HERE = Path(__file__).resolve()
CERTIFICATE = HERE.parents[1] / "analysis" / "PRIME_PREDECESSOR_CERTIFICATE.json"
ALPHABET = (2, 3, 5, 7, 11, 13)
UNIT = ((1, 0), (0, 1))


def require(condition, description):
    if not condition:
        raise ValueError(description)


def multiply(left, right, modulus):
    return tuple(
        tuple(sum(left[i][s] * right[s][j] for s in range(2)) % modulus
              for j in range(2))
        for i in range(2)
    )


def power(matrix, exponent, modulus):
    result = UNIT
    for bit in format(exponent, "b"):
        result = multiply(result, result, modulus)
        if bit == "1":
            result = multiply(result, matrix, modulus)
    return result


def trial_prime(candidate):
    return candidate >= 2 and all(candidate % d != 0
                                  for d in range(2, isqrt(candidate) + 1))


def smooth_tau(m, primes):
    value = 1
    for p in primes:
        exponent = 0
        while m % p == 0:
            m //= p
            exponent += 1
        value *= 1 + exponent
    return value


def max_smooth_tau(bound, primes):
    if not primes:
        return 1
    best = 0
    exponent = 0
    while bound >= 1:
        best = max(best, (exponent + 1) * max_smooth_tau(bound, primes[1:]))
        bound //= primes[0]
        exponent += 1
    return best


def check_small_example(n, primes, exponent, u, v):
    modulus = prod(primes) ** exponent
    require(all(trial_prime(z) for z in (*primes, u, v, n - 1)), "small prime")
    require(u != v and all(z % 2 and z not in primes for z in (u, v)),
            "outside primes")
    require(n % modulus == 0 and (n - 2) % (2 * u * v) == 0, "small CRT")
    require(n - 1 < modulus * u * v, "least positive CRT representative")
    maximum = max_smooth_tau(n - 1, primes)
    last = min(n - 1, 2 * maximum - 3)
    require(all(2 * smooth_tau(n-k, primes) <= k+2 for k in range(1, last + 1)),
            "small smooth-prefix budgets")
    require(last == n - 1 or 2 * maximum <= last + 3, "small tail bound")
    return {"endpoint": n, "alphabet": primes, "exponent": exponent,
            "outside_primes": [u, v], "trial_division_through": isqrt(n - 1),
            "maximum_smooth_tau_le_n_minus_1": maximum,
            "direct_prefix_through": last, "least_positive_CRT_representative": True}


def run():
    raw = CERTIFICATE.read_bytes()
    data = json.loads(raw)
    n = int(data["endpoint"])
    p = n - 1
    exponent = int(data["exponent"])
    require(exponent == 64, "wrong exponent")
    large_factor = prod(ALPHABET) ** exponent
    require(n == int(data["multiplier"]) * large_factor, "endpoint product")
    require(p > 2 and p % 2 == 1, "odd candidate")
    require(all(trial_prime(q) for q in (*ALPHABET, 17, 19)), "prime bases")
    require(set(data["gaussian_parameters"]) == set(map(str, ALPHABET)),
            "witness keys")
    witnesses = []
    for q in ALPHABET:
        t = int(data["gaussian_parameters"][str(q)])
        denominator = t * t + 1
        require(gcd(denominator, p) == 1, "nonunit Cayley denominator")
        inv = pow(denominator, -1, p)
        a = ((t * t - 1) * inv) % p
        b = (2 * t * inv) % p
        matrix = ((a, (-b) % p), (b, a))
        determinant = (matrix[0][0] * matrix[1][1] - matrix[0][1] * matrix[1][0]) % p
        require(determinant == 1, "norm")
        require(power(matrix, n, p) == UNIT, "order does not divide n")
        result = power(matrix, n // q, p)
        require(result[0][0] == result[1][1] and (result[0][1] + result[1][0]) % p == 0,
                "failed Gaussian matrix shape")
        common = gcd(p, *(result[i][j] - UNIT[i][j] for i, j in product(range(2), repeat=2)))
        require(common == gcd(p, result[0][0] - 1, result[1][0]) == 1,
                "nonidentity not certified modulo every prime divisor")
        witnesses.append({"prime": q, "parameter": t, "norm": determinant,
                          "matrix_to_n_identity": True, "difference_gcd": common})
    require(large_factor > isqrt(p) + 1, "insufficient known factored part of p+1")
    large_shift_bound = 2 * (1 + n.bit_length()) ** len(ALPHABET)
    require(large_shift_bound <= 2 ** exponent, "large-shift estimate")
    require((n - 2) % (2 * 17 * 19) == 0, "k=2 witness")
    divisors = sorted(prod(base**e for base, e in zip((2, 17, 19), exponents))
                      for exponents in product((0, 1), repeat=3))
    require(len(set(divisors)) == 8 and all((n - 2) % d == 0 for d in divisors),
            "k=2 divisors")
    return {
        "result": "PASS",
        "certificate_sha256": sha256(raw).hexdigest(),
        "reviewer_source_sha256": sha256(HERE.read_bytes()).hexdigest(),
        "endpoint_bit_length": n.bit_length(), "predecessor_bit_length": p.bit_length(),
        "alphabet": ALPHABET, "exponent": exponent, "multiplier": n // large_factor,
        "known_part_exceeds_isqrt_p_plus_one": True, "witnesses": witnesses,
        "twice_large_shift_smooth_tau_bound": large_shift_bound,
        "small_shift_cutoff": 2 ** exponent, "k2_divisors": divisors,
        "small_examples": [check_small_example(32, (2,), 5, 3, 5),
                           check_small_example(1441440, ALPHABET, 1, 31, 67)],
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2, sort_keys=True))
