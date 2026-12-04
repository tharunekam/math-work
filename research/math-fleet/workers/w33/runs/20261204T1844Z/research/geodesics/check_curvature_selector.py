"""Independent finite verification of the selector-curvature construction."""

from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import platform


def check_dimension(n: int) -> dict:
    d = n - 1
    base_mask = (1 << d) - 1

    def retained(vertex: int, direction: int) -> bool:
        lower = vertex & ~(1 << direction)
        base = lower & base_mask
        selector = lower >> d
        if direction == d:
            return base.bit_count() % 2 == 0
        if selector == 0:
            return base.bit_count() % 2 == 0
        return (base & ((1 << direction) - 1)).bit_count() % 2 == 0

    edges = sum(
        retained(v, i)
        for v in range(1 << n)
        for i in range(n)
        if not (v >> i) & 1
    )
    pair_counts = []
    full_faces = 0
    checked_faces = 0
    for i, j in combinations(range(n), 2):
        odd = 0
        faces = 0
        for v in range(1 << n):
            if (v >> i) & 1 or (v >> j) & 1:
                continue
            count = sum(
                (
                    retained(v, i),
                    retained(v, j),
                    retained(v ^ (1 << i), j),
                    retained(v ^ (1 << j), i),
                )
            )
            full_faces += count == 4
            odd += count % 2
            faces += 1
        checked_faces += faces
        q = Fraction(odd, faces)
        expected = Fraction(1) if (i, j) == (d - 1, d) else Fraction(1, 2)
        assert q == expected, (n, i, j, q, expected)
        pair_counts.append({"i": i, "j": j, "odd_faces": odd, "faces": faces, "q": str(q)})

    assert full_faces == 0
    assert edges == (2 * n + 1) * (1 << (n - 3))
    density = Fraction(edges, n * (1 << (n - 1)))
    assert density == Fraction(1, 2) + Fraction(1, 4 * n)
    fractions = [Fraction(p["q"]) for p in pair_counts]
    theta = sum(min(q, 1 - q) for q in fractions) / len(fractions)
    chi = sum(q * (1 - q) for q in fractions) / len(fractions)
    assert theta == Fraction(1, 2) - Fraction(1, n * (n - 1))
    assert chi == Fraction(1, 4) - Fraction(1, 2 * n * (n - 1))
    canonical_odd_edges = (n + 1) * (1 << (n - 2))
    assert canonical_odd_edges - edges == 1 << (n - 3)

    return {
        "n": n,
        "edges": edges,
        "density": str(density),
        "theta": str(theta),
        "chi": str(chi),
        "faces_checked": checked_faces,
        "full_faces": full_faces,
        "canonical_odd_edges": canonical_odd_edges,
        "pair_counts": pair_counts,
    }


def main() -> None:
    rows = [check_dimension(n) for n in range(3, 11)]
    result = {
        "status": "PASS",
        "exit_status": 0,
        "command": "python3 w33-research/geodesics/check_curvature_selector.py",
        "python_version": platform.python_version(),
        "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "scope": "Independent exact finite enumeration, not Lean or an optimality certificate.",
        "tested_dimensions": list(range(3, 11)),
        "total_faces_checked": sum(r["faces_checked"] for r in rows),
        "total_pair_fractions_checked": sum(len(r["pair_counts"]) for r in rows),
        "rows": rows,
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
