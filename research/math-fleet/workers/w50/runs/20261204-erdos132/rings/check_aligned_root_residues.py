"""Check the regular-root phase representatives in exact integral angle units."""
import json


def check(max_order: int) -> dict:
    counts = {
        "divisor_pairs": 0,
        "ordered_polygon_pairs_examined": 0,
        "exceptional_phases_examined": 0,
        "rotated_directions_projected": 0,
        "ordered_cosine_representatives_checked": 0,
    }
    for n in range(2, max_order + 1):
        modulus = 2 * n

        def fold(exponent: int) -> int:
            reduced = exponent % modulus
            return min(reduced, modulus - reduced)

        internal = sorted({fold(2 * k) for k in range(1, n)})
        assert internal == list(range(2, n + 1, 2)), (n, internal)
        for m in range(1, n + 1):
            if n % m:
                continue
            counts["divisor_pairs"] += 1
            counts["ordered_polygon_pairs_examined"] += n * m
            backbone = {
                (2 * a - 2 * (n // m) * b) % modulus
                for a in range(n)
                for b in range(m)
            }
            assert len(backbone) == n, (n, m)
            for phase in range(modulus):
                counts["exceptional_phases_examined"] += 1
                counts["rotated_directions_projected"] += len(backbone)
                actual = sorted({fold(phase + e) for e in backbone})
                parity = phase % 2
                expected = list(range(parity, n + 1, 2))
                assert actual == expected, (n, m, phase, actual)
                assert len(actual) == (n + 2 - parity) // 2
                counts["ordered_cosine_representatives_checked"] += len(actual)
    return {
        "orders": [2, max_order],
        **counts,
        "result": "All internal and aligned cross representatives agree exactly.",
    }


if __name__ == "__main__":
    print(json.dumps(check(160), indent=2))
