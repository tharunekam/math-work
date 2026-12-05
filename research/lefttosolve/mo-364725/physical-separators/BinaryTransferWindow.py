"""Replay a proper exact simplex interface with a signed 3-minor of magnitude two."""

from itertools import combinations


def subsets(vertices, size):
    return [frozenset(s) for s in combinations(vertices, size)]


def entry(lower, upper):
    if len(upper) != len(lower) + 1 or not lower <= upper:
        return 0
    vertex, = upper - lower
    return (-1) ** sum(t < vertex for t in upper)


def main():
    vertices = list(range(9))
    middle = frozenset(range(5))
    ridges = [middle - {i} for i in range(3)]
    external = [5, 6, 7]
    apex = 8
    private_left = middle - {4}
    private_right = (middle - {0, 3}) | {external[1]}
    generators = ridges + [private_left, private_right]

    def present(face):
        return any(s <= face for s in generators)

    # The relative complex consists precisely of faces containing a minimal generator.
    faces = [sorted((s for s in subsets(vertices, k) if present(s)), key=lambda s: sorted(s))
             for k in range(len(vertices) + 1)]
    assert set(faces[4]) == set(generators)
    assert all(apex not in g for g in generators)

    # Test the literal relative integral chain contraction on every basis vector.
    def cone(face):
        if apex in face:
            return {}
        dest = face | {apex}
        assert present(dest)
        return {dest: entry(face, dest)}

    def boundary(face):
        return {face - {v}: entry(face - {v}, face)
                for v in face if present(face - {v})}

    for grade in faces:
        for face in grade:
            result = {}
            for first, second in [(cone, boundary), (boundary, cone)]:
                for a, coeff in first(face).items():
                    for b, weight in second(a).items():
                        result[b] = result.get(b, 0) + coeff * weight
            assert {f: c for f, c in result.items() if c} == {face: 1}

    targets = [middle | {x} for x in external]
    keep = {middle} | {ridges[i] | {external[i]} for i in range(3)}
    left = {s for s in faces[5] if private_left <= s or s in keep}
    right = set(faces[5]) - left
    assert all(not private_right <= s for s in left)
    assert all(not private_left <= s for s in right)
    assert any(private_left <= s and any(r <= s for r in ridges) for s in left)
    assert any(private_right <= s and any(r <= s for r in ridges) for s in right)
    assert all(sum(entry(r, s) * entry(s, h) for s in faces[5]) == 0
               for r in faces[4] for h in faces[6])

    window = [[sum(entry(r, s) * entry(s, h) for s in left) for h in targets]
              for r in ridges]
    normalized = [[entry(r, middle) * val * entry(middle, h)
                   for h, val in zip(targets, row)] for r, row in zip(ridges, window)]
    assert normalized == [[int(i != j) for j in range(3)] for i in range(3)]
    a, b, c = window
    det = (a[0] * (b[1]*c[2] - b[2]*c[1]) - a[1] * (b[0]*c[2] - b[2]*c[0])
           + a[2] * (b[0]*c[1] - b[1]*c[0]))
    assert abs(det) == 2
    print("relative faces by cardinality", [len(grade) for grade in faces])
    print("cut sides", len(left), len(right), "and one private row on each")
    print("literal transfer", window, "determinant", det)
    print("normalized support", normalized)
    print("all integral cone identities and the full boundary composition verified")


if __name__ == "__main__":
    main()
