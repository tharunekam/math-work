"""Classify physical profiles and check signed invariant factors from the census."""
import json
import sys
from itertools import permutations, product
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form


def vertices(face):
    return [v for v in range(face.bit_length()) if face & (1 << v)]


def canonical(facets, link):
    colors = {}
    for v in range(max(facets + link).bit_length()):
        degree = (sum(bool(s & (1 << v)) for s in facets),
                  sum(bool(s & (1 << v)) for s in link))
        colors.setdefault(degree, []).append(v)
    choices = [permutations(colors[color]) for color in sorted(colors)]
    def relabel(order):
        def image(face):
            return sum(1 << new for new, old in enumerate(order) if face & (1 << old))
        return (tuple(sorted(map(image, facets))), tuple(sorted(map(image, link))))
    return min(relabel([v for group in groups for v in group]) for groups in product(*choices))


def signed_invariants(facets, link):
    boundaries = [{face ^ (1 << v): (-1)**i for i, v in enumerate(vertices(face))}
                  for face in facets]
    ridges = sorted({r for boundary in boundaries for r in boundary}.difference(link))
    matrix = sp.Matrix([[boundary.get(r, 0) for boundary in boundaries] for r in ridges])
    diagonal = smith_normal_form(matrix, sp.ZZ)
    return [abs(int(diagonal[i, i])) for i in range(len(facets))]


def classify(lines):
    groups = {}
    for line in lines:
        if not line.startswith("profile "):
            continue
        a, l = line.strip().split(" |")
        facets = list(map(int, a.split()[1:]))
        link = list(map(int, l.split()))
        identity = canonical(facets, link)
        if identity not in groups:
            groups[identity] = {"facets": facets, "link": link, "multiplicity": 0,
                                "projected_smith": signed_invariants(facets, link)}
        groups[identity]["multiplicity"] += 1
    return list(groups.values())


if __name__ == "__main__":
    with open(sys.argv[1], encoding="utf-8") as output:
        print(json.dumps(classify(output), indent=2))
