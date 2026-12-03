"""Exact finite checks for the moment and balance arguments."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb
import json


def steiner_array():
    starters = [(0, 1, 3), (0, 4, 9), (0, 6, 18), (0, 7, 20),
                (0, 8, 22), (0, 10, 21)]
    triples = [tuple((x + shift) % 37 for x in base)
               for base in starters for shift in range(37)]
    # Signed unit vector = sign*t**exp; t = exp(pi*i*sqrt(2)).
    edges = {}
    for i, vertices in enumerate(triples):
        e = i + 443*i*i
        for a, b in zip(vertices, vertices[1:] + vertices[:1]):
            assert (a, b) not in edges and (b, a) not in edges
            edges[a, b], edges[b, a] = (e, 1), (e, -1)
    assert len(edges) == 2*comb(37, 2)
    centers = defaultdict(list)
    for c in range(37):
        classes = defaultdict(list)
        coefficient_sum = Counter()
        for a in range(37):
            if c != a:
                e, sign = edges[c, a]
                classes[e].append(a)
                coefficient_sum[e] += sign
        assert all(v == 0 for v in coefficient_sum.values())
        assert len(classes) == 18 and all(len(v) == 2 for v in classes.values())
        for pair in classes.values():
            centers[tuple(sorted(pair))].append(c)
    assert len(centers) == comb(37, 2)
    assert all(len(v) == 1 for v in centers.values())
    quartets = 0
    for a,b,c,d in combinations(range(37),4):
        exponents = [edges[a,b][0] + edges[c,d][0],
                     edges[a,c][0] + edges[b,d][0],
                     edges[a,d][0] + edges[b,c][0]]
        assert len(set(exponents)) == 3
        quartets += 1
    return {"triples": len(triples), "balanced_rows": 37,
            "covered_pairs": len(centers), "satisfied_four_point_exclusions": quartets,
            "violated_plucker_identities_by_unit_triangle_argument": quartets}


def first_moment_gap():
    # These are the four unpaired directions at chord 0,1 in the prior
    # independent GP37 rational example. The other fifteen pairs cancel.
    directions = [(1,1),(1,2),(2,3),(-11,-3)]
    z = (Fraction(1), Fraction(0))
    total_imag = 0
    for x,y in directions:
        real, imag = Fraction(x*x-y*y, x*x+y*y), Fraction(2*x*y, x*x+y*y)
        z = (z[0]*real-z[1]*imag, z[0]*imag+z[1]*real)
        total_imag += imag
    assert z == (1,0)
    assert total_imag == Fraction(42,13)
    return {"four_phase_product": "1", "first_moment_imaginary_residual": str(total_imag)}


if __name__ == "__main__":
    minimum_quartets = comb(37,4) - 23*comb(35,2)
    independent_size_mean = Fraction(37*37, 37+2*23)
    assert minimum_quartets == 52360 and 16 < independent_size_mean < 17
    print(json.dumps({"balanced_abstract_example": steiner_array(),
                      "geometric_false_positive_first_moment": first_moment_gap(),
                      "K58_common_quartet_lower_bound": minimum_quartets,
                      "K58_expected_independent_set_lower_bound": str(independent_size_mean)},
                     indent=2))
