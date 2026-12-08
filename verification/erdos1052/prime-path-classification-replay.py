"""Independent exact-integer review of the prime-path ratio classification.

The small-scale trees exhaust all even edge multipliers. A node with prefix
product P and next vertex v has product strictly below P*(v+1)/(v-1),
so one comparison covers every suffix and every larger even multiplier.
"""
from fractions import Fraction
from math import isqrt
import json


def least_divisor(v):
    return next((d for d in range(2, isqrt(v) + 1) if v % d == 0), v)


def target(x, q):
    return Fraction((x + 1) * x ** (q - 1), x ** q + 1)


def certify_tree(start, low, high=None, equality=False):
    """Certify a gap [low,high) or <low if high=None. Optionally seek equality."""
    nodes, exact = [], []

    def visit(path, mass):
        last = path[-1]
        if equality and mass == low:
            exact.append(path)
            nodes.append(dict(vertices=path, stop="equality; every extension increases"))
            return
        if (equality and mass > low) or (high is not None and mass >= high):
            nodes.append(dict(vertices=path, stop="at or above upper endpoint"))
            return
        if mass >= low:
            raise ArithmeticError(("forbidden mass", path, str(mass)))
        m = 2
        rejected = []
        while True:
            vertex = m * last - 1
            if mass * Fraction(vertex + 1, vertex - 1) <= low:
                nodes.append(dict(vertices=path, stop_from_even_multiplier=m,
                                  smaller_composites=rejected))
                return
            divisor = least_divisor(vertex)
            if divisor == vertex:
                visit(path + [vertex], mass * Fraction(vertex + 1, vertex))
            else:
                rejected.append([vertex, divisor])
            m += 2

    visit([start], Fraction(start + 1, start))
    return dict(nodes=len(nodes), equality_vertices=exact, certificate=nodes)


def large_scale_checks(maximum=320):
    # Derive the small table by a divisor search, and derive all mod-11 depths
    # from scratch. No Lean tables or theorem code are read.
    small = {}
    depths = {}
    for r in range(1, 10):
        depths[r] = next(t for t in range(1, 11) if (2**t * (2**r - 1) + 1) % 11 == 0)
    for exponent in range(3, maximum + 1):
        x = 2 ** exponent
        if exponent <= 10:
            t, divisor = next((i, d) for i in range(1, exponent + 1)
                              for v in [2**i * (x - 1) + 1] for d in [least_divisor(v)]
                              if d < v)
            small[exponent] = [t, divisor]
        elif exponent % 10:
            t, divisor = depths[exponent % 10], 11
        else:
            d = exponent // 5
            t, divisor = 2 * d - 1, 2**d + 1
        b = 2**t
        v = b * (x - 1) + 1
        if not (1 <= t <= exponent and 1 < divisor < v and v % divisor == 0):
            raise ArithmeticError(("forbidden vertex", exponent, t, divisor))
        if Fraction(b * x, v) > target(x, 3):
            raise ArithmeticError(("cutoff fails at first exponent", exponent))
    return dict(exponents_checked=[3, maximum], small_scale_exponent_and_factor=small,
                modulus_11_exponent_by_residue=depths,
                multiples_of_ten_rule="If L=5d set t=2d-1 and divisor=2^d+1.")


def main():
    exceptions = {}
    for exponent, q in [(1, 3), (1, 5), (1, 7), (2, 3)]:
        x = 2**exponent
        value = target(x, q)
        exceptions[f"L={exponent},q={q}"] = dict(ratio=str(value), **certify_tree(2*x-1, value, equality=True))
    # The odd-exponent hypothesis matters at L=1. Check the two additional
    # even-exponent witnesses and the other unfiltered small even cases.
    even_checks = {}
    for exponent, q in [(1, 4), (1, 6), (1, 8), (2, 4)]:
        x = 2**exponent
        value = target(x, q)
        tree = certify_tree(2*x-1, value, equality=True)
        even_checks[f"L={exponent},q={q}"] = dict(ratio=str(value), nodes=tree["nodes"],
                                                  equality_vertices=tree["equality_vertices"])
    print(json.dumps(dict(exceptions=exceptions,
                          even_exponent_comparison=even_checks,
                          small_scale_gaps={"L=1": certify_tree(3, target(2, 9), Fraction(3, 2)),
                                            "L=2": certify_tree(7, target(4, 5))},
                          large_scales=large_scale_checks()), indent=2))


if __name__ == "__main__":
    main()
