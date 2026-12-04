"""Check exact integer inequalities for the final term of the variable-width lift."""
import hashlib
import json
import sys
from math import isqrt
from pathlib import Path


def difference(m):
    digits = str(m)
    return int("".join(str(abs(ord(a) - ord(b))) for a, b in zip(digits, digits[1:])) or "0")


def row_for(x, sign, stage):
    m = (x * x - 1) // 8
    width = len(str(m))
    assert width % 2 == 1
    t = 10 ** ((width - 1) // 2)
    q = 10 * t * t
    new_x = (2 * q * q + 4 * q) // 3 + sign * x
    new_m = (new_x * new_x - 1) // 8
    d = difference(new_m)
    n = 8 * d + 1
    cut = q * q // 100
    hundred_a = d // cut - (q ** 3 // 5) // cut
    c = 18 if sign > 0 else 2
    center80 = 3200*t**3 + 8*t*hundred_a - 2*hundred_a + 100*t + 185 - 10*c*c
    assert center80 % 2 == 1
    square80 = 6400 * n
    error_numerator = abs(square80 - center80*center80)
    error_denominator_lower = 80 * (80 * isqrt(n) + center80)
    assert error_denominator_lower > 0
    millionth_bound = (1_000_000*error_numerator + error_denominator_lower-1) // error_denominator_lower
    low = d % cut
    if sign * x % 6 == 1:
        preceding_digit = 6
    elif sign * x % 6 == 5:
        preceding_digit = 3
    else:
        preceding_digit = 0 if sign > 0 else 9
    lower_cluster = (low // (q*t)) % 10
    return new_x, {
        "stage": stage, "width": width, "input_sign": sign,
        "preceding_digit": preceding_digit, "observed_lower_cluster_digit": lower_cluster,
        "error_upper_bound_in_millionths": millionth_bound,
        "within_one_eightieth": (center80-1)**2 < square80 < (center80+1)**2,
        "square": isqrt(n)**2 == n,
    }


def run():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    paths = []
    for initial_index in (14, 15, 16):
        for pattern in ((1,), (-1,), (1,-1), (-1,1)):
            x = 2*initial_index + 1
            rows = []
            for stage in range(6):
                x, row = row_for(x, pattern[stage % len(pattern)], stage)
                rows.append(row)
            paths.append({"initial_triangular_index": initial_index, "sign_pattern": pattern, "rows": rows})
    return {
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "description": "Exact comparisons for twelve input orbits. Initial indices need no triangular difference.",
        "number_of_paths": len(paths), "number_of_comparisons": sum(len(p["rows"]) for p in paths),
        "paths": paths, "original_problem_solved": False,
    }


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
