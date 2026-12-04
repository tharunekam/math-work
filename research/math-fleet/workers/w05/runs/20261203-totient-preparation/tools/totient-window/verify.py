#!/usr/bin/env python3
"""Check both sieves and the integer window against independent, small oracles."""

from __future__ import annotations
import ast
import itertools
import math
from pathlib import Path
import random
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MAX64 = 2**64 - 1
MAX128 = 2**128 - 1
FLAGS = ["-std=c++17", "-O3", "-Wall", "-Wextra", "-Wconversion", "-Werror"]

DRIVER = r'''
#include "totient.hpp"
#include <iostream>
int main() {
    char mode;
    totient::U64 a, b, c, d;
    while (std::cin >> mode >> a) {
        if (mode == 's') {
            std::cout << totient::integer_sqrt(a) << '\n';
            continue;
        }
        std::cin >> b >> c >> d;
        try {
            const auto value = totient::exact_product(a, b, c, d);
            std::cout << totient::decimal(value) << '\n';
        } catch (const std::domain_error& e) {
            std::cout << e.what() << '\n';
        } catch (const std::overflow_error& e) {
            std::cout << e.what() << '\n';
        }
    }
}
'''


def factor_phi(n: int) -> int:
    if n == 0:
        return 0
    remaining, value = n, n
    p = 2
    while p * p <= remaining:
        if remaining % p == 0:
            value = value // p * (p - 1)
            while remaining % p == 0:
                remaining //= p
        p += 1 if p == 2 else 2
    return value // remaining * (remaining - 1) if remaining > 1 else value


def invoke(binary: Path, *args: object) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [binary, *map(str, args)], text=True, capture_output=True, timeout=30
    )


def expected_windows(first: int, last: int, period: list[int], minimum: int):
    output, runs = [], []
    values = []
    for n in range(first, last + 1):
        product = math.prod(factor_phi(i) for i in range(n, n + 3))
        q, r = divmod(product, period[n % len(period)])
        assert r == 0
        output.append(f"value\t{n}\t{q}")
        values.append(q)
    start = first
    for value, group in itertools.groupby(values):
        length = sum(1 for _ in group)
        if length >= minimum:
            runs.append(f"run\t{start}\t{length}\t{value}")
        start += length
    return output, runs


def check_sieves(binary: Path) -> int:
    # These reference values also have a separate Mathlib kernel check.
    source = (ROOT / "TotientReference.lean").read_text()
    reference = ast.literal_eval(re.search(r"=\s*(\[[\d,\s]+\])", source)[1])
    from_definition = [sum(math.gcd(n, a) == 1 for a in range(n)) for n in range(501)]
    assert reference == from_definition[:len(reference)]
    assert from_definition == list(map(factor_phi, range(len(from_definition))))
    trials = 0
    for first, last in [
        (0, 0), (0, 1), (1, 1), (2, 3), (48, 50), (120, 129),
        (0, 1200), (1670, 1720), (65511, 65591),
        (2**32 - 12, 2**32 + 14), (10**12 - 4, 10**12 + 4),
    ]:
        expected = [f"{n}\t{factor_phi(n)}" for n in range(first, last + 1)]
        methods = [["--segment-size", n] for n in (1, 7, 64, 1024)]
        if last < 100000:
            methods.append(["--method", "dense"])
        for method in methods:
            p = invoke(binary, "phi", first, last, *method)
            assert p.returncode == 0 and p.stdout.splitlines() == expected, (method, p.stderr)
            trials += 1
    return trials


def check_windows(binary: Path) -> int:
    tests = [
        (0, 0, [1], 1), (0, 9, [1], 2), (3, 6, [1], 1),
        (4, 50, [1, 2, 4, 8, 2], 1), (9, 214, [4, 8, 1, 2, 4], 2),
        (97, 150, [8, 4], 77), (40000000, 40000011, [1, 4, 2], 1),
    ]
    rng = random.Random(811)
    for _ in range(8):
        first = rng.randrange(3, 3000)
        period = [2**rng.randrange(4) for _ in range(rng.randrange(1, 12))]
        tests.append((first, first + rng.randrange(4, 45), period, rng.randrange(1, 5)))
    count = 0
    for first, last, period, minimum in tests:
        expected, runs = expected_windows(first, last, period, minimum)
        base = ["scan", first, last, "--denominators", ",".join(map(str, period)),
                "--min-run", minimum]
        methods = [["--segment-size", n] for n in (1, 3, 67)]
        if last <= 100000:
            methods.append(["--method", "dense"])
        for method in methods:
            p = invoke(binary, *base, *method, "--emit-values")
            assert p.returncode == 0, p.stderr
            lines = p.stdout.splitlines()
            assert [line for line in lines if line.startswith("value\t")] == expected
            assert [line for line in lines if line.startswith("run\t")] == runs
            assert len(lines) == len(expected) + len(runs)
            assert p.stderr.rstrip() == (
                f"complete\tfirst={first}\tlast={last}\tvalues={len(expected)}\truns={len(runs)}"
            )
            count += 1
    assert max(int(line.rsplit("\t", 1)[1]) for line in expected_windows(
        40000000, 40000011, [1, 4, 2], 1)[0]) > MAX64
    assert expected_windows(0, 9, [1], 2)[1]
    return count


def check_arithmetic(binary: Path) -> tuple[int, int]:
    rng = random.Random(3239)
    cases = [
        (0, MAX64, MAX64, 19), (1, 2, 3, 0), (2, 3, 5, 11),
        (MAX64, 274177, 67280421310721, 1), (2**63, 2**63, 4, 1),
        (2**63, 2**63, 4, 2), (MAX64, MAX64, MAX64, MAX64),
        (2**63, 2**63, 4, 3), (MAX64 - 1, MAX64 - 1, MAX64 - 1, 4),
    ]
    for _ in range(400):
        a, b, c = (rng.getrandbits(rng.randrange(1, 65)) for _ in range(3))
        cases.append((a, b, c, rng.choice([1, a or 1, b or 1, c or 1, rng.randrange(1, 2**32)])))
    roots = [0, 1, 2, MAX64]
    for r in (2, 3, 255, 65537, 2**32 - 2, 2**32 - 1):
        roots.extend([r*r - 1, r*r, r*r + 1])
    expected = []
    for a, b, c, d in cases:
        if d == 0:
            expected.append("zero denominator")
        elif a*b*c % d:
            expected.append("nonintegral quotient")
        elif a*b*c // d > MAX128:
            expected.append("quotient exceeds unsigned 128-bit range")
        else:
            expected.append(str(a*b*c // d))
    commands = [f"p {a} {b} {c} {d}" for a, b, c, d in cases]
    commands += [f"s {r}" for r in roots]
    expected += [str(math.isqrt(n)) for n in roots]
    p = subprocess.run([binary], text=True, input="\n".join(commands)+"\n",
                       capture_output=True, check=True, timeout=30)
    assert p.stdout.splitlines() == expected
    return len(cases), len(roots)


def check_errors(binary: Path) -> int:
    cases = [
        (["phi", 4, 3], "FIRST exceeds LAST"),
        (["phi", 0, 8, "--segment-size", 0], "segment size"),
        (["phi", -1, 1], "unsigned 64-bit"),
        (["phi", 0, 2**64], "unsigned 64-bit"),
        (["phi", 2**32, 2**32, "--method", "dense"], "dense sieve"),
        (["scan", 1, 2], "requires --denominators"),
        (["scan", 1, 3, "--denominators", "1,0"], "must be positive"),
        (["scan", 1, 3, "--denominators", "1,"], "unsigned 64-bit"),
        (["scan", 1, 3, "--denominators", 1, "--min-run", 0], "must be positive"),
        (["scan", 0, 3, "--denominators", "1,1,3"], "at start 2: nonintegral quotient"),
        (["scan", MAX64-2, MAX64-1, "--denominators", 1], "LAST + 2"),
        (["phi", 0, 7, "--method", "dense", "--segment-size", 1], "segmented sieve"),
    ]
    for args, message in cases:
        p = invoke(binary, *args)
        assert p.returncode != 0 and message in p.stderr and "complete\t" not in p.stderr, p
    return len(cases)


def main():
    with tempfile.TemporaryDirectory(dir=ROOT) as path:
        build = Path(path)
        binary = build / "totient-window"
        subprocess.run(["g++", *FLAGS, ROOT / "main.cpp", "-o", binary], check=True)
        driver = build / "arithmetic-driver.cpp"
        driver.write_text(DRIVER)
        arithmetic = build / "arithmetic-driver"
        subprocess.run(["g++", *FLAGS, "-I", ROOT, driver, "-o", arithmetic], check=True)
        sieves = check_sieves(binary)
        windows = check_windows(binary)
        cases, roots = check_arithmetic(arithmetic)
        failures = check_errors(binary)
        print(f"PASS: {sieves} totient intervals, {windows} window scans, {cases} integer "
              f"product cases, {roots} integer square roots, {failures} rejected inputs.")


if __name__ == "__main__":
    main()
