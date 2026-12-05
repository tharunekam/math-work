"""Reconstruct Paul D. Hanna's A263190 table using the defining coefficient identity."""

import hashlib
import json
from math import factorial
from pathlib import Path


def known_power_coefficient(known, degree, exponent):
    # P(0)=1. From P*(P^m)'=m*P'*P^m, if b_j=[x^j]P^m, then
    # j*b_j=sum(((m+1)*i-j)*a_i*b_(j-i), i=1..j).
    power = [1]
    for j in range(1, degree + 1):
        total = sum(
            ((exponent + 1) * i - j) * known[i] * power[j-i]
            for i in range(1, min(len(known), j + 1))
        )
        value, remainder = divmod(total, j)
        assert not remainder, (degree, j, remainder)
        power.append(value)
    return power[degree]


def main():
    folder = Path(__file__).resolve().parent
    data = (folder / "bfile.txt").read_bytes()
    official = {}
    for line in data.decode("ascii").splitlines():
        line = line.split("#", 1)[0].strip()
        if line:
            index, value = map(int, line.split())
            assert index not in official
            official[index] = value
    assert sorted(official) == list(range(max(official) + 1))
    assert official[0] == 1

    sequence = [1]
    for k in range(1, max(official) + 1):
        m = (k + 1) ** 2
        known = known_power_coefficient(sequence, k, m)
        term, remainder = divmod(factorial(k + 1) ** 2 - known, m)
        assert remainder == 0 and term == official[k], k
        sequence.append(term)
        assert term >= 0
        half = (k - 1) // 2
        fibbinary_odd_index = k % 2 == 1 and half & (half >> 1) == 0
        assert (term % 2 == 1) == fibbinary_odd_index, k

    report = {
        "source": "https://oeis.org/A263190/b263190.txt",
        "source_sha256": hashlib.sha256(data).hexdigest(),
        "indices": [0, len(sequence) - 1],
        "coefficients_compared": len(sequence),
        "negative_terms": sum(a < 0 for a in sequence),
        "odd_positive_indices": sum(a % 2 for a in sequence[1:]),
        "zero_indices": [k for k, a in enumerate(sequence) if a == 0],
        "parity_mismatches": 0,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
