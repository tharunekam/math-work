"""Verify a fixed nine-vertex integral example and its complete-skeleton extension."""

from itertools import combinations
from math import comb
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent


def subsets(vertices, size):
    return set(combinations(sorted(vertices), size))


def joined(apex, face):
    return tuple(sorted((apex, *face)))


def cone_tetrahedra(vertices, apex):
    return {joined(apex, face) for face in subsets(set(vertices) - {apex}, 3)}


def boundary_coefficient(row, col):
    if len(row) + 1 != len(col) or not set(row).issubset(col):
        return 0
    other, = set(col) - set(row)
    return (-1) ** col.index(other)


def determinant(rows, columns):
    assert len(rows) == len(columns)
    a = [[boundary_coefficient(row, col) for col in columns] for row in rows]
    sign, last = 1, 1
    for k in range(len(a) - 1):
        piv = next((i for i in range(k, len(a)) if a[i][k]), None)
        if piv is None:
            return 0
        if piv != k:
            sign = -sign
            a[piv], a[k] = a[k], a[piv]
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                numerator = a[k][k] * a[i][j] - a[i][k] * a[k][j]
                assert numerator % last == 0
                a[i][j] = numerator // last
        last = a[k][k]
    return sign * a[-1][-1]


def verify(vertices, triangles, tetrahedra):
    singletons = subsets(vertices, 1)
    edges = subsets(vertices, 2)
    faces = singletons | edges | triangles | tetrahedra
    assert all(face[:i] + face[i+1:] in faces for face in faces
               if len(face) > 1 for i in range(len(face)))
    assert triangles <= subsets(vertices, 3) and tetrahedra <= subsets(vertices, 4)
    chart_edges = sorted(edge for edge in edges if 0 not in edge)
    star_triangles = sorted(joined(0, edge) for edge in chart_edges)
    assert set(star_triangles) <= triangles
    chart_triangles = sorted(t for t in triangles if 0 not in t)
    d2 = determinant(chart_edges, star_triangles)
    d3 = determinant(chart_triangles, sorted(tetrahedra))
    assert abs(d2) == abs(d3) == 1
    branch = [t for t in triangles if sum(set(t) <= set(f) for f in tetrahedra) >= 3]
    return {
        "f_vector": [len(singletons), len(edges), len(triangles), len(tetrahedra)],
        "signed_degree_two_minor": d2,
        "signed_degree_three_minor": d3,
        "triangle_chart_rows": chart_triangles,
        "tetrahedra": sorted(tetrahedra),
        "common_vertex_of_all_branch_triangles": sorted(set.intersection(*(set(t) for t in branch))),
        "fewest_original_tetrahedra_avoiding_an_apex": min(
            sum(v not in f for f in tetrahedra) for v in vertices),
    }


def example():
    vertices = set(range(9))
    first = {0, 1, 2, 3, 4, 5}
    second = {0, 1, 2, 3, 6, 7, 8}
    interface = (0, 1, 2, 3)
    forced = cone_tetrahedra(first, 4)
    second_cone = cone_tetrahedra(second, 6)
    replaced = (1, 2, 3, 6)
    assert replaced in second_cone
    second_basis = (second_cone - {replaced}) | {interface}
    local_rows = sorted(subsets(second - {0}, 3))
    assert abs(determinant(local_rows, sorted(second_basis))) == 1
    forced |= second_basis - {interface}

    local_triangles = subsets(first, 3) | subsets(second, 3)
    mixed_edges = subsets(vertices, 2) - (subsets(first, 2) | subsets(second, 2))
    triangles = local_triangles | {joined(0, edge) for edge in mixed_edges}
    first_tree = verify(vertices, triangles, forced)
    remaining = subsets(vertices - {0}, 3) - local_triangles
    final = forced | {joined(0, t) for t in remaining}
    extension = verify(vertices, subsets(vertices, 3), final)
    assert forced <= final
    assert len(remaining) == comb(8, 3) - len(forced)
    assert len(remaining) == 27
    assert first_tree["fewest_original_tetrahedra_avoiding_an_apex"] > 7
    assert not first_tree["common_vertex_of_all_branch_triangles"]
    return {
        "dimension": 3, "vertex_count": 9, "vertices": sorted(vertices),
        "bags": [sorted(first), sorted(second)], "interface": interface,
        "actual_X_triangles": sorted(triangles), "actual_X": first_tree,
        "extension_Y": extension, "missing_triangle_count_before": len(remaining),
        "missing_triangle_count_after": 0, "source_definition": "mo-364725",
        "canonical_statement_blob": "94f33fe0d27ee2528a59907c08ccc93217e8ae62",
    }


if __name__ == "__main__":
    result = example()
    destination = HERE / "nine-vertex-bag-certificate.json"
    if destination.exists():
        assert json.loads(destination.read_text()) == json.loads(json.dumps(result))
    else:
        destination.write_text(json.dumps(result, indent=2) + "\n")
    for key in ["actual_X", "extension_Y"]:
        item = result[key]
        print(key, item["f_vector"], item["signed_degree_two_minor"],
              item["signed_degree_three_minor"])
