"""Validate the two missing base cases in the elementary-expansion classification."""
from itertools import combinations
from onepoint_replay import determinant, incidences

TRACE = [[128,0],[8,7],[16,3],[64,4],[32,6],[2,0],[4,1],[130,0],[5,1],[10,7],[144,3],[12,1],[17,7],[20,0],[72,4],[66,3],[34,6],[33,1],[68,4],[36,6],[40,2],[48,3],[9,5],[18,5],[65,3],[160,1],[132,5],[192,0],[161,1]]
TRIANGLES = "124 125 145 234 348 458 568 256 236 138 128 278 678 237 137 167 136".split()


def singletons(mask):
    return [1 << i for i in range(mask.bit_length()) if mask & (1 << i)]


def edge_triangle_seed():
    X = {0, 1}
    for lower, v in TRACE:
        top = lower | (1 << v)
        assert lower and not lower & (1 << v) and top not in X and lower not in X
        assert all(top ^ b in X for b in singletons(lower))
        X.update([lower, top])
    assert all(s in X for s in range(256) if s.bit_count() <= 2)
    assert [s for s in X if s.bit_count() == 4] == [163]
    missing = {s for s in range(256) if s.bit_count() == 3 and s not in X}
    histogram = {j: 0 for j in range(5)}
    for q in range(256):
        if q.bit_count() == 4:
            histogram[sum((q ^ b) in missing for b in singletons(q))] += 1
    assert len(missing) == 34 and histogram == {0:1, 1:0, 2:47, 3:12, 4:10}
    Y = {s for s in range(256) if (s & ~1).bit_count() <= 3}
    assert X <= Y and all(s in Y for s in range(256) if s.bit_count() <= 3)
    print("dimension 3, codimension 5:", len(TRACE), "elementary pairs, missing",len(missing),histogram)


def triangle_seed():
    faces = [sum(1 << (int(i)-1) for i in t) for t in TRIANGLES]
    A = incidences(faces)
    assert len(A) == 24 and min(map(len, A.values())) >= 2
    parts = [{v} for v in range(8)]
    selected = []
    for e in sorted(A):
        v, w = [i.bit_length()-1 for i in singletons(e)]
        left, right = (next(p for p in parts if v in p), next(p for p in parts if w in p))
        if left is right:
            selected.append(e)
        else:
            parts.remove(right)
            left.update(right)
    assert len(parts) == 1 and len(selected) == len(faces) == 17
    det = determinant([[A[e].get(j, 0) for j in range(17)] for e in selected])
    assert abs(det) == 1
    print("dimension 5, codimension 3: edges", len(A), "triangles",len(faces),"cotree determinant",det)


if __name__ == "__main__":
    edge_triangle_seed()
    triangle_seed()
