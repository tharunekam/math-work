"""Reproduce a forest correction for the CRT digit box, using rational arithmetic."""
from fractions import Fraction
from math import gcd

from check_mixed_weights import heaviest


def disjoint_prime_forest(weights, vertices):
    """A forest suffices. The greedy maximum-weight forest maximizes its discount."""
    component = {v: v for v in vertices}

    def root(x):
        while component[x] != x:
            x = component[x]
        return x

    possible = sorted(((weights[x] * weights[y], x, y)
                       for x in vertices for y in vertices if x < y and gcd(x, y) == 1),
                      reverse=True)
    edges = []
    for weight, x, y in possible:
        u, v = root(x), root(y)
        if u != v:
            component[u] = v
            edges.append((weight, x, y))
    return edges


def exclude_at_most_40():
    heaviest_rows = heaviest()
    weights = {m: Fraction(1, d) for d, m in heaviest_rows}
    upper_unadjusted = sum(Fraction(1, d) for d, _ in heaviest_rows[:40])
    replacement = Fraction(1, heaviest_rows[40][0])
    forced = set()
    while True:
        edges = disjoint_prime_forest(weights, forced)
        upper = upper_unadjusted - sum(w for w, _, _ in edges)
        print(len(forced), "forced classes; union upper bound", upper)
        if upper < 1:
            return upper
        new_forced = {m for d, m in heaviest_rows[:40]
                      if upper - Fraction(1, d) + replacement < 1}
        if not new_forced - forced:
            raise AssertionError("No further forced classes")
        forced |= new_forced


if __name__ == "__main__":
    print("Certified deficit for 40 classes:", 1 - exclude_at_most_40())
