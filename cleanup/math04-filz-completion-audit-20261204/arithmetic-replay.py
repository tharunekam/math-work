#!/usr/bin/env python3
"""Offline arithmetic replay of the pinned canonical Filz proof, Python 3.9+.

From the artifact directory, use
    python3 arithmetic-replay.py --receipt arithmetic-replay-receipt.json
A supervisor runs an isolated worker and records its actual exit code, hashes,
timestamps, stderr and parsed JSON stdout. The worker also runs independently:
    python3 -I arithmetic-replay.py --worker
There is no Lean invocation. Integers and Fractions are used for every check.
"""

import argparse
import bisect
import hashlib
import itertools
import json
import math
from pathlib import Path
import platform
import re
import subprocess
import sys
from datetime import datetime, timezone
from fractions import Fraction
from time import monotonic_ns


SOURCE_SHA = "563bd5b208ba1e1a1049d408560148c0f90fe927d6e95e1b5e87584d6ec45b7d"
BASE = 90953418231753380142
SCRIPT = Path(__file__).resolve()


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def section(source, begin, end):
    require(source.count(begin) == 1, f"expected one section marker {begin!r}")
    after = source.partition(begin)[2]
    require(end in after, f"missing end marker {end!r}")
    return after.partition(end)[0]


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_prime_dag(source):
    dag = section(source, "namespace Erdos473MatchingPrimeDAG\n",
                  "end Erdos473MatchingPrimeDAG")
    data, marker, dispatch = dag.partition("def blocks : Array (Array Row) := #[")
    require(marker and re.search(r"^def size : ℕ := 4722$", dispatch, re.M),
            "missing canonical table size or dispatch")
    order = dispatch.partition("]")[0].split(",")
    require(order == [f"block{i}" for i in range(74)], "block dispatch order")

    primes = []
    factors_checked = 0
    blocks = re.findall(r"^def block(\d+) : Array Row := #\[\n(.*?)\]\n",
                        data, re.M | re.S)
    require(len(blocks) == 74, "expected 74 primality blocks")
    for number, body in blocks:
        require(len(primes) == 64 * int(number), f"wrong offset for block {number}")
        lines = body.splitlines()
        require(len(lines) == (64 if int(number) < 73 else 50),
                f"wrong size for block {number}")
        for row in lines:
            match = re.fullmatch(r"\((\d+),(\d+),\[([\d,]*)\]\),?", row)
            require(match, f"unparsed primality record {row!r}")
            p, witness = map(int, match.groups()[:2])
            ids = [int(i) for i in match[3].split(",") if i]
            index = len(primes)
            if p == 2:
                require(index == 0 and not ids, "wrong base prime")
            else:
                require(ids and all(0 <= i < index for i in ids),
                        f"forward or missing factor of prime row {index}")
                factors = [primes[i] for i in ids]
                require(math.prod(factors) == p - 1 < 2**96, f"factor product row {index}")
                require(pow(witness, p - 1, p) == 1, f"full exponent row {index}")
                require(all(pow(witness, (p - 1) // q, p) != 1 for q in factors),
                        f"prime divisor exponent row {index}")
                factors_checked += len(factors)
            primes.append(p)
    require(len(primes) == len(set(primes)) == 4722, "DAG uniqueness or size")
    return primes, {
        "passed": True, "blocks": len(blocks), "rows": len(primes),
        "distinct_certified_primes": len(set(primes)), "base_prime_rows": 1,
        "full_exponent_checks": len(primes) - 1,
        "factor_exponent_checks_with_multiplicity": factors_checked,
        "maximum_certified_prime": max(primes),
        "maximum_exponent_bit_length": (max(primes) - 1).bit_length(),
    }


def check_finite_cover(source, primes):
    data = section(source, "def groups : Array Group := #[\n", "]\ndef g (i")
    rows = data.splitlines()
    require(len(rows) == 288, "expected 288 finite-cover records")
    lo = 40000
    for index, row in enumerate(rows):
        match = re.fullmatch(r"⟨(\d+),(\d+),(\d+),(\d+),(\d+),(\d+)⟩,?", row)
        require(match, f"unparsed finite group {index}")
        hi, *refs = map(int, match.groups())
        require(all(0 <= i < len(primes) for i in refs), f"bad prime index {index}")
        p, two, six, q, r = [primes[i] for i in refs]
        d, e = (q - p) // 2, (r - q) // 2
        require((two, six, q, r) == (p + 2, p + 6, p + 2*d, p + 2*d + 2*e),
                f"gap or twin reference failure at group {index}")
        require(0 < d <= e and 40000 <= lo <= hi < p, f"invalid interval {index}")
        require(p//2 + 2*(hi//10000) + d <= lo, f"room in interval {index}")
        require(2*hi + 1 <= p + 10000*d, f"long-gap inequality {index}")
        require(hi + 9998*(2*d + e - 1) <= p + 9999, f"short-gap inequality {index}")
        if index == 0:
            require(hi == 44920, "first upper endpoint")
        last = {"start_inclusive": lo, "end_inclusive": hi,
                "p": p, "p_plus_two": two, "p_plus_six": six, "q": q, "r": r}
        lo = hi + 1
    require(lo == BASE + 1 and p > BASE + 2, "final endpoint or strengthened pair")
    require(BASE % 2 == 0 and BASE + 3 == 5 * 18190683646350676029,
            "arithmetic exclusion of p=B+1")

    data = section(source, "theorem small {n : ℕ}", "end Erdos473MatchingFiniteData")
    cutoffs = list(map(int, re.findall(r"Nat.lt_or_ge n (\d+)", data)))
    records = re.findall(r"exact ⟨(\d+),by omega,by omega,([^\n]+)", data)
    require(len(records) == 12, "expected twelve small dispatch records")
    require(cutoffs == [int(p) for p, _ in records[:-1]], "small dispatch order")
    ranges = []
    lo = 57
    for p, body in records:
        p = int(p)
        pairs = [(int(q), int(i)) for q, i in
                 re.findall(r"Nat.Prime (\d+) from certified (\d+)", body)]
        require([q for q, _ in pairs] == [p, p + 2, p + 6], f"small tuple {p}")
        require(all(0 <= i < len(primes) and primes[i] == q for q, i in pairs),
                f"small tuple reference {p}")
        hi = min(p - 1, 39999)
        require(lo <= hi < p and p//2 + 7 <= lo, f"small interval at {p}")
        ranges.append([lo, hi, p])
        lo = hi + 1
    require(lo == 40000, "gap at small-to-large finite interface")
    return {"passed": True, "group_count": len(rows), "prime_references_checked": 5*len(rows),
            "first_inclusive": [40000, 44920], "last_group": last,
            "endpoint_B_plus_3_divided_by_5": (BASE + 3)//5,
            "small_dispatch_intervals_inclusive_lo_hi_and_p": ranges}


def check_factorial_ratio(source):
    encoded = re.findall(r"^def packed : ℕ := (0x[0-9a-f]+)$", source, re.M)
    require(len(encoded) == 1, "expected one packed coefficient vector")
    packed = int(encoded[0], 16)
    z = {j: ((packed >> (15*j)) % 32768) - 10000 for j in range(1, 901)}
    coeff = {j: j*value for j, value in z.items()}
    balance, height = sum(z.values()), sum(map(abs, coeff.values()))
    require(balance == 0 and height <= 4120000, "factorial balance or height")
    left = 27**10000 * math.prod(j**v for j, v in z.items() if v > 0)
    right = 10**10000 * math.prod(j**(-v) for j, v in z.items() if v < 0)
    require(left <= right, "positive-product bound for factorial growth")
    return coeff, {"passed": True, "coefficient_count": len(z), "balance": balance,
                   "height_numerator": height, "height_denominator": 10000,
                   "height_upper_numerator": 4120000, "growth_product_inequality": left <= right,
                   "growth_lhs_bits": left.bit_length(), "growth_rhs_bits": right.bit_length()}


def check_shell_credit(source, coeff):
    limit = 125000
    increments = [0] * (limit + 1)
    for j, weight in coeff.items():
        for m in range(j, limit + 1, j):
            increments[m] += weight
    floor_sum = list(itertools.accumulate(increments))
    # F(m) changes by exactly j*z_j when m is a multiple of j.
    # Independent direct formula at the endpoints and regular interior points.
    spots = sorted({0, 1, limit} | set(range(37, limit + 1, 997)))
    for m in spots:
        require(floor_sum[m] == sum(c*(m//j) for j, c in coeff.items()), f"floor sum {m}")

    deci_limits = [10**i for i in range(11)]
    deci_values = [25, 26, 28, 30, 32, 35, 38, 42, 46, 52, 59, 68]
    rows = re.findall(r"^def c(\d+) : cumulative (\d+) = (\d+) :=", source, re.M)
    require(len(rows) == 26 and all(a == b for a, b, _ in rows), "checkpoint names")
    checkpoints = {int(a)*1000: int(value) for a, _, value in rows}
    require(set(checkpoints) == set(range(0, limit + 1, 5000)), "checkpoint indices")
    require(checkpoints[0] == 0, "checkpoint zero")
    observed = {}
    total = 0
    for m in range(1, limit + 1):
        u, v = (33*m)//34, (33*(m + 1) - 1)//34
        left, right = floor_sum[u] + 10000*(u == 0), floor_sum[v] + 10000*(v == 0)
        excess = max(0, floor_sum[m] - min(left, right))
        denominator = m*(m + 1)
        deci = deci_values[bisect.bisect_left(deci_limits, denominator)]
        total += excess*deci*100000000//(10*denominator) + 1
        if m in checkpoints:
            observed[m] = total
            require(total == checkpoints[m], f"cumulative shell credit at {m}")
    require(total == 12368280909 and total <= 12400000000, "final shell credit or budget")
    return {"passed": True, "method": "divisor increments and cumulative floor sums",
            "direct_floor_sum_crosschecks": len(spots), "shells": limit,
            "nonzero_checkpoints": len(observed), "measured_cumulative_credits": observed,
            "integer_credit_total": total, "budget_upper_bound": 12400000000,
            "credit_real_scaling_denominator": 10**12}


def check_margin():
    # Rational consequence of the real estimates derived in the review.
    # The factorial error <= 824*(2/N + 1/sqrt(N)) is <1e-6 for N>=B.
    root_lo = 9000000000
    factorial_error_cap = Fraction(824*2, BASE) + Fraction(824, root_lo)
    require(root_lo**2 <= BASE and factorial_error_cap < Fraction(1, 10**6),
            "conservative normalized factorial error")
    require(BASE//125001 >= 10**14, "tail estimate threshold")
    margin = (Fraction(99, 3400) - Fraction(124, 10000)
              - Fraction(412*11081, 10000*125001) - Fraction(413*2, 10**9)
              - Fraction(1, 10**6))
    require(margin > Fraction(1306, 100000) > Fraction(127, 10000), "theta margin")
    return {"passed": True, "arithmetic_only": True, "floor_B_div_125001": BASE//125001,
            "theta_lower_coefficient": str(margin), "target_coefficient": "127/10000",
            "positive_excess": str(margin - Fraction(127, 10000))}


def run_worker(source_path):
    data = source_path.read_bytes()
    require(digest(data) == SOURCE_SHA, "source bytes differ from pinned SHA-256")
    require(len(data) == 420808 and data.count(b"\n") == 10697, "source size or lines")
    source = data.decode("utf-8")
    primes, dag = check_prime_dag(source)
    finite = check_finite_cover(source, primes)
    coeff, ratio = check_factorial_ratio(source)
    return {"source_sha256": digest(data), "source_bytes": len(data),
            "source_newlines": data.count(b"\n"), "prime_dag": dag, "finite_cover": finite,
            "factorial_ratio": ratio, "shell_credits": check_shell_credit(source, coeff),
            "normalized_theta_margin": check_margin()}


def utc_now():
    return datetime.now(timezone.utc).isoformat(timespec="microseconds").replace("+00:00", "Z")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=SCRIPT.with_name("proof.lean"))
    parser.add_argument("--worker", action="store_true")
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    source = args.source.resolve()
    if args.worker:
        print(json.dumps(run_worker(source), sort_keys=True, indent=2))
        return 0

    command = [sys.executable, "-I", str(SCRIPT), "--worker", "--source", str(source)]
    start_time, start_tick = utc_now(), monotonic_ns()
    run = subprocess.run(command, capture_output=True)
    elapsed, end_time = monotonic_ns() - start_tick, utc_now()
    receipt = {
        "purpose": "Offline replay of finite numerical claims and rational margins in the pinned source",
        "scope": "Python integer and rational arithmetic, without Lean elaboration or an official checker",
        "observed_start_utc": start_time, "observed_finish_utc": end_time, "elapsed_nanoseconds": elapsed,
        "launcher_argv": [sys.executable, *sys.argv], "worker_argv": command, "cwd": str(Path.cwd()),
        "python_version": platform.python_version(), "script_sha256": digest(SCRIPT.read_bytes()),
        "input_sha256": digest(source.read_bytes()), "worker_exit_status": run.returncode,
        "worker_stdout_sha256": digest(run.stdout), "worker_stderr": run.stderr.decode("utf-8"),
        "worker_stdout": json.loads(run.stdout) if run.returncode == 0 else run.stdout.decode("utf-8"),
    }
    report = json.dumps(receipt, sort_keys=True, indent=2) + "\n"
    if args.receipt:
        args.receipt.write_text(report, encoding="utf-8")
    print(report, end="")
    return run.returncode


if __name__ == "__main__":
    sys.exit(main())
