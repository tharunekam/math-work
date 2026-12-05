"""Replay the exact ternary checks for the 5-adic selection example."""
import json
from math import isqrt


def allowed_root(value):
    rest = value
    for prime in (2, 5):
        while rest % prime == 0:
            rest //= prime
    return rest == 1


def verify_ternary(target):
    roots = [z for z in range(1, isqrt(target)+1) if allowed_root(z)]
    matches = []
    tests = 0
    for z in roots:
        remaining = target-z*z
        # The two unrestricted roots can be ordered x <= y, including x = 0.
        for x in range(isqrt(remaining//2)+1):
            y_squared = remaining-x*x
            y = isqrt(y_squared)
            tests += 1
            if y*y == y_squared:
                matches.append([z, x, y])
    return {
        "target": target,
        "root_bound": isqrt(target),
        "allowed_roots": roots,
        "square_tests": tests,
        "representations_with_sorted_free_roots": matches,
    }


def main():
    n = 3_486_794_951
    m = 139_471_798
    canonical_exponents = [b for b in range(10) if pow(9, b, 25) == n%25]
    alternative = [3, 25, 8691, 58406]
    assert canonical_exponents == [0] and n == 1 + 25*m
    assert sum(root*root for root in alternative) == n
    checks = [verify_ternary(target) for target in (m, n-1)]
    assert all(not check["representations_with_sorted_free_roots"] for check in checks)
    print(json.dumps({
        "n": n,
        "m": m,
        "exponents_b_in_0_through_9_with_9_power_b_congruent_n_mod_25": canonical_exponents,
        "exact_quotient_(n-1)/25": (n-1)//25,
        "alternative_roots": alternative,
        "alternative_sum_of_squares": sum(root*root for root in alternative),
        "ternary_checks": checks,
    }, indent=2))


if __name__ == "__main__":
    main()
