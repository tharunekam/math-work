"""Construct witnesses for smooth-modulus Fibonacci sums in selected index ranges."""
import argparse
import json
from math import gcd
from pathlib import Path

from decimal_extended_prime_cover import EXTENDED_PERIODS
from decimal_extra_prime_cover import residues


def fib_pair(index, modulus):
    a, b = 0, 1 % modulus
    for bit in bin(index)[2:]:
        even = a * (2 * b - a) % modulus
        odd = (a * a + b * b) % modulus
        a, b = (even, odd) if bit == "0" else (odd, (even + odd) % modulus)
    return a, b


def merge_classes(x, a, y, b):
    divisor = gcd(a, b)
    if (y - x) % divisor:
        raise ArithmeticError("inconsistent index congruences")
    quotient = b // divisor
    multiple = (y - x) // divisor * pow(a // divisor, -1, quotient) % quotient if quotient > 1 else 0
    period = a * quotient
    return (x + a * multiple) % period, period


def local_seed(p, period, ordinary_class, square_class, residue):
    two_part = period & -period
    f = residues(p, period)
    lift = residues(p * p, 2 * period)
    for s in range(ordinary_class % two_part, period, two_part):
        if (lift[s + period] - lift[s]) % (p * p) == 0:
            continue
        for t in range(square_class % two_part, period, two_part):
            if (f[s] + f[t] * f[t] - residue) % p == 0:
                return s, t
    raise ArithmeticError("the checked local table has no witness")


def construct(modulus, residue, ordinary_start=2, square_start=2):
    if modulus < 1 or min(ordinary_start, square_start) < 0:
        raise ValueError("use a positive modulus and nonnegative index bounds")
    exponents = {}
    leftover = modulus
    for p in [2, 5] + [p for p, _ in EXTENDED_PERIODS]:
        e = 0
        while leftover % p == 0:
            leftover //= p
            e += 1
        if e:
            exponents[p] = e
    if leftover != 1:
        raise ValueError("the modulus has a factor outside the certified prime set")

    binary = max(3, exponents.get(2, 0))
    quinary = exponents.get(5, 0)
    enlarged = modulus * 2 ** (binary - exponents.get(2, 0))
    t0 = 0 if residue % 2 else 1
    s0 = {1: 2, 3: 4, 5: 8, 7: 10}[(residue - t0) % 8]

    local = []
    t, t_period = t0, 12
    for p, period in EXTENDED_PERIODS:
        if p in exponents:
            s_seed, t_seed = local_seed(p, period, s0, t0, residue)
            local.append((p, period, s_seed))
            t, t_period = merge_classes(t, t_period, t_seed, period)
    t = square_start + (t - square_start) % t_period
    ft = fib_pair(t, enlarged)[0]
    target = (residue - ft * ft) % enlarged

    n = s0
    for e in range(3, binary):
        if (fib_pair(n, 2 ** (e + 1))[0] - target) % 2 ** (e + 1):
            n += 6 * 2 ** (e - 2)
    period = 6 * 2 ** (binary - 2)
    for p, local_period, s_seed in local:
        n, period = merge_classes(n, period, s_seed, local_period)
    if quinary:
        five_index = next(i for i in range(n % 4, 20, 4) if (fib_pair(i, 5)[0] - target) % 5 == 0)
        for e in range(1, quinary):
            step = 4 * 5 ** e
            modulus_next = 5 ** (e + 1)
            five_index = next(five_index + j * step for j in range(5)
                              if (fib_pair(five_index + j * step, modulus_next)[0] - target) % modulus_next == 0)
        n, period = merge_classes(n, period, five_index, 4 * 5 ** quinary)

    parameter, parameter_period = 0, 1
    for p, _, _ in local:
        digit_index, power = 0, 1
        for _ in range(1, exponents[p]):
            low = power * p
            high = low * p
            before = fib_pair(n + period * digit_index, high)[0]
            after = fib_pair(n + period * (digit_index + power), high)[0]
            assert (target - before) % low == (after - before) % low == 0
            slope = (after - before) // low % p
            digit = (target - before) // low * pow(slope, -1, p) % p
            digit_index += digit * power
            power *= p
        parameter, parameter_period = merge_classes(parameter, parameter_period, digit_index, power)

    ordinary_period = period * parameter_period
    s = ordinary_start + (n + period * parameter - ordinary_start) % ordinary_period
    assert (fib_pair(s, modulus)[0] + fib_pair(t, modulus)[0] ** 2 - residue) % modulus == 0
    assert fib_pair(s, 2)[0] == 1
    return {"ordinary_index": s, "square_index": t, "ordinary_period": ordinary_period,
            "square_seed_period": t_period, "modulus": modulus, "residue": residue % modulus}


def self_test():
    from math import prod

    all_primes = [2, 5] + [p for p, _ in EXTENDED_PERIODS]
    q = prod(all_primes) ** 2
    for modulus, target in [(1, -1), (13 ** 5, 123456), (2 ** 8 * 5 ** 6, -321),
                            (2 ** 9 * 13 ** 4 * 37 ** 3 * 59 ** 2, 123456789),
                            (q, q // 7 + 987654321)]:
        a, b = 10 ** 30 + 3, 10 ** 30 + 7
        result = construct(modulus, target, a, b)
        assert a <= result["ordinary_index"] < a + result["ordinary_period"]
        assert b <= result["square_index"] < b + result["square_seed_period"]
        if modulus == q:
            reference = json.loads(Path(__file__).with_name("decimal-constructive-example.json").read_text())
            assert {key: str(value) for key, value in result.items()} == reference["witness"]
        print("checked", len(str(modulus)), "modulus digits,", len(str(result["ordinary_index"])),
              "ordinary-index digits")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modulus", type=int, nargs="?")
    parser.add_argument("residue", type=int, nargs="?")
    parser.add_argument("--ordinary-start", type=int, default=2)
    parser.add_argument("--square-start", type=int, default=2)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    else:
        if args.modulus is None or args.residue is None:
            parser.error("supply a modulus and a residue, or --self-test")
        print(json.dumps(construct(args.modulus, args.residue, args.ordinary_start, args.square_start), indent=2))


if __name__ == "__main__":
    main()
