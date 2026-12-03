#!/usr/bin/env python3
"""Independent fixed-degree Euler/square-root replay, with frozen-source bindings."""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations
from math import factorial
import argparse
import json

N = 9


def zero():
    return [Q(0)] * (N+1)


def multiply(a, b):
    return [sum(a[i]*b[n-i] for i in range(n+1)) for n in range(N+1)]


def inverse(a):
    assert a[0] == 1
    b = [Q(1)]
    for n in range(1, N+1):
        b.append(-sum(a[i]*b[n-i] for i in range(1, n+1)))
    return b


def square_root(a):
    assert a[0] == 1
    b = [Q(1)]
    for n in range(1, N+1):
        b.append((a[n]-sum(b[i]*b[n-i] for i in range(1, n)))/2)
    return b


def exponential_by_finite_taylor(a):
    assert a[0] == 0
    power = zero()
    power[0] = 1
    result = zero()
    for degree in range(N+1):
        for n in range(N+1):
            result[n] += power[n]/factorial(degree)
        power = multiply(power, a)
    return result


def literal_euler(selected):
    divisors = [(1, 1)]
    for p in selected:
        divisors += [(p*d, -mu) for d, mu in divisors]
    result = zero()
    result[0] = 1
    for d, mu in divisors:
        factor = zero()
        factor[0] = 1
        if d <= N:
            if mu == 1:
                factor[d] = -1
            else:
                for n in range(d, N+1, d):
                    factor[n] = 1
        result = multiply(result, factor)
    return result


def data(selected):
    r = literal_euler(selected)
    root = square_root(r)
    inv_root = inverse(root)
    a = [inv_root[n]-root[n] for n in range(N+1)]
    reciprocal = inverse(r)
    # Integrate -R'/R, rather than importing a Ramanujan/cumulant engine.
    logarithm = zero()
    for n in range(1, N+1):
        logarithm[n] = -sum(i*r[i]*reciprocal[n-i] for i in range(1, n+1))/n
    return a, logarithm


def selection_weight(selected, primes):
    w = Q(1)
    for p in primes:
        w *= Q(1 if p in selected else p, p+1)
    return w


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--source-sha256", required=True)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--manifest-sha256", required=True)
    args = parser.parse_args()
    bindings = []
    for path, expected in [(args.source,args.source_sha256),
                           (args.manifest,args.manifest_sha256)]:
        assert sha256(path.read_bytes()).hexdigest() == expected
        bindings.append({"name":path.name, "sha256":expected})
    author_manifest = json.loads(args.manifest.read_text())
    for row in author_manifest["files"] + author_manifest["input_bindings"]:
        path = args.manifest.parent / row["path"]
        raw = path.read_bytes()
        assert sha256(raw).hexdigest() == row["sha256"]
        assert len(raw) == row["bytes"]

    primes = (3, 5, 7)
    states = [frozenset(c) for size in range(4)
              for c in combinations(primes, size)]
    rows = {s:data(s) for s in states}
    actual, mean_log = zero(), zero()
    for s in states:
        w = selection_weight(s, primes)
        a, logarithm = rows[s]
        for n in range(N+1):
            actual[n] += w*a[n]
            mean_log[n] += w*logarithm[n]

    # Baseline from exp(-mean_log), then algebraic square root and inverse.
    baseline_r = exponential_by_finite_taylor([-v for v in mean_log])
    baseline_root = square_root(baseline_r)
    baseline_inv = inverse(baseline_root)
    baseline_a = [baseline_inv[n]-baseline_root[n] for n in range(N+1)]
    baseline_b = [(baseline_inv[n]+baseline_root[n])/2 for n in range(N+1)]

    centered_mean, variance, third = zero(), zero(), zero()
    for s in states:
        w = selection_weight(s, primes)
        centered = [rows[s][1][n]-mean_log[n] for n in range(N+1)]
        assert centered[:3] == [0,0,0]
        second = multiply(centered, centered)
        cube = multiply(second, centered)
        for n in range(N+1):
            centered_mean[n] += w*centered[n]
            variance[n] += w*second[n]
            third[n] += w*cube[n]
    assert centered_mean == zero()
    even_remainder = multiply(baseline_a, [v/8 for v in variance])
    odd_remainder = multiply(baseline_b, [v/24 for v in third])
    assert all(actual[n] == baseline_a[n]+even_remainder[n]+odd_remainder[n]
               for n in range(N+1))

    # Complete prime two directly on the same eight odd states. At first-row
    # index9 no additional divisor dilation can occur because gcd(1,9)=1.
    full_first_row = Q(0)
    for s in states:
        a_even, _ = data(s | {2})
        assert a_even[9] == rows[s][0][9]
        full_first_row += selection_weight(s, primes)*(2*rows[s][0][9]+a_even[9])/3
    assert full_first_row == actual[9]
    assert actual[9] == Q(4753,98304)
    assert baseline_a[9] == Q(4849,98304)
    assert actual[9]-baseline_a[9] == -Q(1,1024)
    assert mean_log[3] == Q(1,12) and mean_log[9] == Q(1,36)
    assert variance[6] == Q(3,16) and variance[9] == Q(3,16)
    assert third[9] == -Q(3,32)
    assert even_remainder[9] == Q(3,1024)
    assert odd_remainder[9] == -Q(1,256)

    raw_moment_defects, raw_moment_coefficients = {}, {}
    for order in (3,5):
        mean_power = zero()
        mean_power[0] = 1
        for _ in range(order):
            mean_power = multiply(mean_power, mean_log)
        expected_power = zero()
        for s in states:
            power = zero()
            power[0] = 1
            for _ in range(order):
                power = multiply(power, rows[s][1])
            for n in range(N+1):
                expected_power[n] += selection_weight(s,primes)*power[n]
        raw_moment_defects[order] = expected_power[9]-mean_power[9]
        raw_moment_coefficients[order] = expected_power[9]
    assert raw_moment_defects == {3:-Q(3,64),5:Q(15,8)}
    assert raw_moment_coefficients[3] == Q(641,1512)
    assert baseline_a[9]+even_remainder[9] == Q(5137,98304)

    # Single mixed-divisor moment, not a degree15 series or coefficient search.
    mean15 = second15 = Q(0)
    for s in (frozenset(),frozenset({3}),frozenset({5}),frozenset({3,5})):
        divisors = [(1,1)]
        for p in s:
            divisors += [(p*d,-mu) for d,mu in divisors]
        y15 = sum(mu*d for d,mu in divisors if 15 % d == 0)
        w = selection_weight(s,(3,5))
        mean15 += w*y15
        second15 += w*y15*y15
    variance15 = second15-mean15*mean15
    assert variance15 == Q(3527,576)
    assert variance15 == Q(3**3+5**3+15**3,24**2)

    result = {
        "status":"PASS", "repository":"tharunekam/open-math-agents",
        "source_bindings":bindings, "degree":N,
        "odd_primes":list(primes), "odd_states":8,
        "additional_prime_two_states":8,
        "a9":str(actual[9]), "mean_log_baseline9":str(baseline_a[9]),
        "defect9":str(actual[9]-baseline_a[9]),
        "centered_variance_coefficient6":str(variance[6]),
        "centered_third_moment_coefficient9":str(third[9]),
        "variance_remainder9":str(even_remainder[9]),
        "third_moment_remainder9":str(odd_remainder[9]),
        "raw_third_moment_defect9":str(raw_moment_defects[3]),
        "raw_fifth_moment_defect9":str(raw_moment_defects[5]),
        "raw_third_moment_coefficient9":str(raw_moment_coefficients[3]),
        "positive_reservoir9":str(baseline_a[9]+even_remainder[9]),
        "isolated_mixed_divisor_variance_Y15":str(variance15),
        "all_author_manifest_files_and_inputs_hash_matched":True,
        "full_prime_two_completed_first_row9":str(full_first_row),
        "method":"Literal Euler factors; algebraic square root/inverse; logarithm by integrating -R'/R; finite Taylor baseline.",
        "author_engine_imported_or_executed":False,
        "universal_theorem_inferred_from_finite_test":False,
        "range_scan":False, "first_row_negativity_claim":False, "lean_claim":False,
    }
    output = Path(__file__).with_name("INTEGRALITY_DEGREE9_REPLAY.json")
    output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({"status":"PASS","a9":str(actual[9]),
                      "baseline9":str(baseline_a[9]),"defect9":str(actual[9]-baseline_a[9])}))


if __name__ == "__main__":
    main()
