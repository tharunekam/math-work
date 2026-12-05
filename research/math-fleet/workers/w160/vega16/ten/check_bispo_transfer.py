"""Check the single-vertex exchange in Bispo's 2025 thesis, Proposition 3.1.3, p. 30.

The assertion tested is that an arbitrary sparse half of the modified blow-up in
the indicated subcase lifts by the displayed exchange. The original graph has
an independent half. This example concerns that lifting step alone.

Source: César Augusto dos Santos Bispo, Metades esparsas em grafos livres
de triângulos, Universidade de São Paulo (2025), section 3.1.
https://teses.usp.br/teses/disponiveis/45/45134/tde-21082025-115625/
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from model import EDGES


def edges(s):
    return sum(s[i] * s[j] for i, j in EDGES)


def half_of(s, w):
    return 2 * sum(s) == sum(w) and all(0 <= a <= b for a, b in zip(s, w))


def main():
    # Eight Andrasfai classes, six crown classes, then the two omitted apices.
    w = [1] * 8 + [7, 5, 1, 1, 5, 1, 0, 0]
    revised = w.copy()
    for source, target in [(10, 2), (13, 3)]:
        revised[source] -= 1
        revised[target] += 1
    s = [0] * 16
    s[2], s[8], s[9], s[12] = 2, 2, 5, 5
    assert min(w[:14]) > 0 and sum(w) == 28
    assert half_of(s, revised) and s[2] == revised[2] and s[3] == 0 and s[9] > s[8]
    assert edges(s) == 14 and 50 * edges(s) <= sum(w) ** 2
    for target, expected in [(10, 17), (13, 19)]:
        old = s.copy()
        old[2] -= 1
        old[target] += 1
        assert half_of(old, w) and edges(old) == expected
        assert 50 * edges(old) > sum(w) ** 2
    alternate = [0] * 16
    alternate[6], alternate[7], alternate[8], alternate[12] = 1, 1, 7, 5
    assert half_of(alternate, w) and edges(alternate) == 0
    print("vertices=28 half=14 modified_edges=14 restored_edges=17 "
          "exchanged_edges=19 independent_alternate_edges=0")


if __name__ == "__main__":
    main()
