"""Enumerate axis-aligned leaves of the parity selector block graph."""

from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
import platform


def check(d: int, k: int) -> dict:
    n = d + k
    base_mask = (1 << d) - 1

    def sign(v: int, i: int) -> int:
        x, y = v & base_mask, v >> d
        if i < d:
            mask = (1 << i) - 1 if y.bit_count() % 2 else base_mask ^ (1 << i)
            exponent = (x & mask).bit_count()
        else:
            j = i - d
            exponent = x.bit_count() + (y & (((1 << k) - 1) ^ (1 << j))).bit_count()
        return 1 if exponent % 2 == 0 else -1

    signs = [[sign(v, i) for i in range(n)] for v in range(1 << n)]
    edges = sum(signs[v][i] == 1 for v in range(1 << n) for i in range(n) if not (v >> i) & 1)
    assert edges == (2 * n + 1) * 2 ** (n - 3)
    assert (n + 1) * 2 ** (n - 2) - edges == 2 ** (n - 3)

    # Curvature and square-freeness are computed from actual edge signs,
    # independently of the symbolic leaf formulas below.
    odd_face = {}
    full_faces = 0
    for i, j in combinations(range(n), 2):
        for v in range(1 << n):
            if (v >> i) & 1 or (v >> j) & 1:
                continue
            a, b, c, e = signs[v][i], signs[v][j], signs[v ^ (1 << i)][j], signs[v ^ (1 << j)][i]
            full_faces += a == b == c == e == 1
            odd_face[i, j, v] = a * b * c * e == -1
    assert full_faces == 0

    leaves = pair_tests = face_visits = 0
    for assignment in product((-1, 0, 1), repeat=n):
        leaves += 1
        free = [i for i, bit in enumerate(assignment) if bit == -1]
        free_base = [i for i in free if i < d]
        dp, kp = len(free_base), sum(i >= d for i in free)
        fixed_ones = sum(1 << i for i, bit in enumerate(assignment) if bit == 1)
        q_list = []
        for i, j in combinations(free, 2):
            corners = [fixed_ones]
            for h in free:
                if h not in (i, j):
                    corners += [v ^ (1 << h) for v in corners]
            count = sum(odd_face[i, j, v] for v in corners)
            q = Fraction(count, len(corners))
            if j < d:
                expected = Fraction(1, 2) if kp else Fraction((fixed_ones >> d).bit_count() % 2)
            elif i >= d:
                expected = Fraction(0)
            elif any(h > i for h in free_base):
                expected = Fraction(1, 2)
            else:
                suffix = (fixed_ones & base_mask) >> (i + 1)
                expected = Fraction(1 - suffix.bit_count() % 2)
            assert q == expected, (d, k, assignment, i, j, q, expected)
            q_list.append(q)
            pair_tests += 1
            face_visits += len(corners)
        var = (sum(q * (1 - q) for q in q_list) / len(q_list)) if q_list else Fraction(0)
        if dp and kp:
            expected_var = Fraction(comb(dp, 2) + (dp - 1) * kp, 4 * comb(dp + kp, 2))
        else:
            expected_var = Fraction(0)
        assert var == expected_var, (d, k, assignment, var, expected_var)

    return {
        "d": d, "k": k, "n": n, "edges": edges,
        "density": str(Fraction(edges, n * 2 ** (n - 1))),
        "global_chi": str(Fraction(comb(d, 2) + (d - 1) * k, 4 * comb(n, 2))),
        "full_faces": full_faces, "geometric_faces": len(odd_face),
        "all_axis_aligned_leaves": leaves, "pair_fractions_checked": pair_tests,
        "restricted_face_visits": face_visits,
    }


def main() -> None:
    rows = [check(d, k) for d, k in ((2, 1), (2, 2), (3, 2), (3, 3), (4, 3), (4, 4))]
    print(json.dumps({
        "status": "PASS", "exit_status": 0,
        "command": "python3 w33-research/geodesics/check_parity_selector_block.py",
        "python_version": platform.python_version(),
        "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "scope": "Finite exact enumeration; neither Lean nor an extremality assertion.",
        "total_leaves": sum(r["all_axis_aligned_leaves"] for r in rows),
        "total_pair_fractions": sum(r["pair_fractions_checked"] for r in rows),
        "total_restricted_face_visits": sum(r["restricted_face_visits"] for r in rows),
        "rows": rows,
    }, indent=2))


if __name__ == "__main__":
    main()
