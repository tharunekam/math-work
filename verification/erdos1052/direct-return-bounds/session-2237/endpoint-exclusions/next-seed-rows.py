"""Enumerate and verify every row preceding the second arithmetic odd-seed prime."""
import json
from math import isqrt


def row_certificate(k, first, stride, stop, parity):
    result = []
    for index in range(stop):
        q = first + stride * index
        if index == 0:
            witness = ["first"]
        elif index in parity:
            kind, exponent = parity[index]
            expected = q - 1 if kind == "evenNegative" else 1
            assert exponent % 2 == (kind == "oddReturn")
            assert pow(pow(53, 2**k, q), exponent, q) == expected
            witness = [kind, exponent]
        else:
            factor = next(d for d in range(2, isqrt(q) + 1) if q % d == 0)
            witness = ["factor", factor]
        result.append({"i": index, "q": q, "witness": witness})
    return result


def certificates():
    return {
        18: row_certificate(18, 210817253377, 8836349952, 11,
                            {1: ("evenNegative", 69826)}),
        24: row_certificate(24, 3453757685761, 565526396928, 81, {
            22: ("oddReturn", 33837), 25: ("evenNegative", 87380),
            27: ("evenNegative", 92998), 30: ("oddReturn", 60855),
            36: ("oddReturn", 354837), 51: ("evenNegative", 160414),
            55: ("evenNegative", 514950)}),
    }


if __name__ == "__main__":
    print(json.dumps(certificates(), indent=2))
