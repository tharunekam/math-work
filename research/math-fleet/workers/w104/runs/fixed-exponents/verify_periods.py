"""Independent distinct-degree factorization and compatibility check for the census."""
import json
import math
from functools import reduce
from pathlib import Path


def divrem(dividend, divisor):
    quotient = 0
    offset = dividend.bit_length() - divisor.bit_length()
    while offset >= 0:
        quotient |= 1 << offset
        dividend ^= divisor << offset
        offset = dividend.bit_length() - divisor.bit_length()
    return quotient, dividend


def common_factor(a, b):
    while b:
        a, b = b, divrem(a, b)[1]
    return a


SQUARE_BYTE = [sum(((b >> j) & 1) << (2*j) for j in range(8)) for b in range(256)]


def square(value):
    blocks = value.to_bytes((value.bit_length()+7)//8, "big")
    return reduce(lambda acc, b: (acc << 16) | SQUARE_BYTE[b], blocks, 0)


def degree_spectrum(d):
    # Direct binomial coefficients are independent of the producer's bit product.
    polynomial = sum((math.comb(d, j) % 2) << j for j in range(1, d))
    spectrum = {}
    r = 1
    frobenius = 2
    while polynomial != 1:
        frobenius = divrem(square(frobenius), polynomial)[1]
        block = common_factor(polynomial, frobenius ^ 2)
        if block != 1:
            degree = block.bit_length()-1
            assert degree % r == 0
            spectrum[r] = degree//r
            # Remove every multiplicity of these factors before the next degree.
            while block != 1:
                quotient, rem = divrem(polynomial, block)
                assert rem == 0
                polynomial = quotient
                block = common_factor(polynomial, block)
            if polynomial == 1:
                break
            frobenius = divrem(frobenius, polynomial)[1]
        r += 1
        assert r <= d-1
    return spectrum


def check_row(d, record):
    spectrum = degree_spectrum(d)
    assert spectrum.pop(1) == 2 and spectrum.pop(2) == 1
    compatible = []
    for degree in spectrum:
        n = math.lcm(2, degree)
        if math.gcd(d, pow(2, n, d)-1) == 1:
            compatible.append(n)
    first = min(compatible, default=None)
    assert first == record["first_even_unit_degree"], (d, first, record)
    if first:
        cardinality = 4 + sum(r*c for r, c in spectrum.items() if first % r == 0)
        assert cardinality == record["fiber_size"]
    return spectrum


if __name__ == '__main__':
    path = Path(__file__).parent
    with (path/'one-fiber-1023.json').open() as file:
        table = json.load(file)
    assert list(map(int, table)) == [d for d in range(5, 1024, 2) if d % 3]
    blind = {}
    for d, record in table.items():
        spectrum = check_row(int(d), record)
        if record["first_even_unit_degree"] is None:
            blind[d] = spectrum
    print(json.dumps(dict(checked=len(table), with_obstruction=len(table)-len(blind),
                          no_obstruction=blind), indent=2))
