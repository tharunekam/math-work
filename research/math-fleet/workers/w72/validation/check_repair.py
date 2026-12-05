"""Exhaustively check the finite cyclic Sidon repair for moduli 0 through 15."""

from itertools import combinations, combinations_with_replacement


def is_sidon(marks, modulus=None):
    sums = [a + b for a, b in combinations_with_replacement(marks, 2)]
    if modulus:
        sums = [s % modulus for s in sums]
    return len(set(sums)) == len(sums)


def check_repair():
    ordinary = collisions = half_modulus = 0
    for modulus in range(16):
        for size in range(modulus + 1):
            for marks in combinations(range(modulus), size):
                if not is_sidon(marks):
                    continue
                ordinary += 1
                gaps = {a - b: (a, b) for b, a in combinations(marks, 2)}
                assert len(gaps) == size * (size - 1) // 2
                conflicts = {
                    pair for gap, pair in gaps.items()
                    if gap <= modulus - gap and modulus - gap in gaps
                }
                collisions += bool(conflicts)
                half_modulus += modulus % 2 == 0 and modulus // 2 in gaps
                removed = {a for a, _ in conflicts}
                kept = [a for a in marks if a not in removed]
                assert is_sidon(marks, modulus) == (not conflicts)
                assert is_sidon(kept, modulus)
                assert len(marks) <= len(kept) + len(conflicts)

    print(f"Ordinary Sidon subsets checked: {ordinary}")
    print(f"Subsets with cyclic collisions: {collisions}")
    print(f"Subsets with a half-modulus difference: {half_modulus}")
    print("Cyclic projection criterion and cardinality repair passed.")


if __name__ == "__main__":
    check_repair()
