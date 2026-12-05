"""Check the seventh-root character identity and the auxiliary local obstruction."""
from itertools import combinations
import json

from verify_eisenstein import singer_marks


WEIGHTS = ((2, 0, 0), (0, 1, 0), (-2, 0, 1), (1, -1, -1))


def weight(d):
    residue = d % 7
    return WEIGHTS[min(residue, 7 - residue)]


def add(left, right, factor=1):
    return tuple(x + factor * y for x, y in zip(left, right))


def character_check(marks):
    k = len(marks)
    modulus = k * (k - 1) + 1
    assert modulus % 7 == 0 and marks[-1] < modulus
    diffs = [b - a for a, b in combinations(marks, 2)]
    occupied = set(diffs)
    assert len(occupied) == len(diffs) == (modulus - 1) // 2 and all(d > 0 for d in occupied)
    profile = (0, 0, 0)
    counts = [0, 0, 0]
    for d in range(1, (modulus + 1) // 2):
        multiplicity = int(d in occupied) + int(modulus - d in occupied)
        counts[multiplicity] += 1
        profile = add(profile, weight(d), multiplicity - 1)
    n = [sum(a % 7 == j for a in marks) for j in range(7)]
    norm = (sum(x * x for x in n), 0, 0)
    for i, j in combinations(range(7), 2):
        norm = add(norm, weight(j - i), n[i] * n[j])
    assert counts[0] == counts[2]
    assert norm == add((k - 1, 0, 0), profile)
    return dict(k=k, span=marks[-1], doubled=counts[2], beta=profile, norm=norm)


def cropped_singer(k):
    points, _ = singer_marks(k)
    m = k * k + k + 1
    index = max(range(k + 1), key=lambda j: (points[(j + 1) % (k + 1)] - points[j - 1]) % m)
    start = points[(index + 1) % (k + 1)]
    return sorted((a - start) % m for j, a in enumerate(points) if j != index)


def cubic(t):
    return t**3 + t*t - 2*t - 1


def test_local(ell, beta):
    e2 = ell * ell
    roots = [t for t in range(ell) if cubic(t) % ell == 0]
    assert len(roots) == 3
    counts = []
    for root in roots:
        lifts = [t for t in range(root, e2, ell) if cubic(t) % e2 == 0]
        assert len(lifts) == 1
        t = lifts[0]
        assert all((z*z - t*z + 1) % ell for z in range(ell))
        for a in range(ell):
            for b in range(ell):
                assert ((a*a + t*a*b + b*b) % ell == 0) == (a == 0 and b == 0)
        shift = beta[0] + beta[1]*t + beta[2]*t*t - 1
        if shift % ell == 0:
            continue
        blocked = [k for k in range(e2) if k % ell and (k + shift) % ell == 0 and (k + shift) % e2]
        assert len(blocked) == ell - 1
        counts.append(len(blocked))
    return len(counts)


if __name__ == "__main__":
    small = 0
    for k, bound in ((3, 6), (5, 16)):
        for seq in combinations(range(1, bound + 1), k - 1):
            marks = (0, *seq)
            if len({b-a for a, b in combinations(marks, 2)}) == k*(k-1)//2:
                character_check(marks)
                small += 1
    profiles = [character_check(cropped_singer(k)) for k in (5, 17, 19, 31, 47)]
    local = sum(test_local(p, beta) for p in (13, 41, 83) for beta in
                [(0, 0, 0), *WEIGHTS, *(row["beta"] for row in profiles)])
    print(json.dumps({"small_rulers": small, "singer_crops": profiles,
                      "unit_class_checks": local}, indent=2))
