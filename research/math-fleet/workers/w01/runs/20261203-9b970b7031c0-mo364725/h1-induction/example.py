"""Check the face counts on three representatives of the explicit family."""
from itertools import combinations
import json
from math import comb


def faces(vertices, size):
    return {frozenset(s) for s in combinations(vertices, size)}


def check(m):
    base_vertices = range(1, m)
    five = frozenset(range(1, 6))
    new_ridge = five - {1}
    missing_triangle = frozenset({1, 6, 7})
    base = faces(base_vertices, 0) | faces(base_vertices, 1) | faces(base_vertices, 2)
    base.update(faces(base_vertices, 3) - {missing_triangle})
    base.update(five - {i} for i in (2, 3, 4, 5))
    base.add(frozenset({2, 3, 6, 7}))
    cone = base | {face | {0} for face in base}
    assert five not in cone and new_ridge not in cone
    assert faces(five, 4) - {new_ridge} <= cone
    final = cone | {five, new_ridge}
    assert all(face - {v} in final for face in final for v in face)
    assert faces(range(m), 2) <= final
    tops = [face for face in final if len(face) == 5]
    assert tops and not frozenset.intersection(*tops)
    missing3 = faces(range(m), 3) - final
    missing4 = faces(range(m), 4) - final
    assert missing3 == {missing_triangle}
    assert len(missing4) == comb(m - 1, 4) - 5 >= 3 * (m - 4)
    return {"vertices": m, "dimension": 4, "missing_triangles": len(missing3),
            "missing_tetrahedra": len(missing4), "top_faces": len(tops),
            "common_top_vertex": False}


if __name__ == "__main__":
    print(json.dumps([check(m) for m in (8, 10, 12)], indent=2))
