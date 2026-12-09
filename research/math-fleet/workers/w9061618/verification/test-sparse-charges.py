"""Replay the sparse two-height bound on independent, nonempty and empty row patterns."""
import itertools
import json
from fractions import Fraction


def replay():
    cases = 0
    nested = 0
    ratio = Fraction(0)
    for n in range(8):
        for gap, scale, cap in itertools.product(range(1, 5), (1, 3, 7), (1, 2, 5)):
            for mask in range(1 << n):
                bits = [gap * i + i // 3 for i in range(n)]
                upper = max((bits[i] + gap for i in range(n) if (mask >> i) & 1), default=0)
                charges = [(cap * (1 << b) // scale) if (mask >> i) & 1 else 0
                           for i, b in enumerate(bits)]
                assert ((1 << gap) - 1) * sum(charges) * scale <= cap * (1 << upper)
                cases += 1
    for n in range(1, 10):
        for outer in range(1 << n):
            total = 0
            for k in range(n):
                if not ((outer >> k) & 1):
                    continue
                exponent = 4 * k + k // 4
                # Maximal admissible distinct inner exponents saturate each active row.
                inner = sum(4 * (1 << s) for s in range(exponent, -1, -4))
                assert 15 * inner <= 64 * (1 << exponent)
                total += inner
            terminal = 1 << (4 * (n - 1) + (n - 1) // 4)
            assert 225 * total <= 1024 * terminal
            assert total <= 5 * terminal
            ratio = max(ratio, Fraction(total, terminal))
            nested += 1
    return {"sparse_cases": cases, "nested_cases": nested,
            "largest_observed_ratio": str(ratio), "two_height_factor": "1024/225"}


if __name__ == "__main__":
    print(json.dumps(replay(), sort_keys=True))
