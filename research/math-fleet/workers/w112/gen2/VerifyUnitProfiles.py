"""Verify every physical result certificate in a degree-nine census, using Python only."""
from collections import Counter
import json
import sys


def boundary(face):
    vertices = [i for i in range(face.bit_length()) if face & (1 << i)]
    return {face ^ (1 << vertex): (-1) ** j for j, vertex in enumerate(vertices)}


def determinant(matrix):
    a = [row[:] for row in matrix]
    previous = sign = 1
    for k in range(len(a) - 1):
        i = next((j for j in range(k, len(a)) if a[j][k]), None)
        if i is None:
            return 0
        if i != k:
            a[k], a[i] = a[i], a[k]
            sign = -sign
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                numerator = a[k][k] * a[i][j] - a[i][k] * a[k][j]
                assert numerator % previous == 0
                a[i][j] = numerator // previous
        previous = a[k][k]
    return sign * a[-1][-1]


def field_rank(matrix, modulus):
    pivots = {}
    for row in matrix:
        word = [a % modulus for a in row]
        for j in range(len(word)):
            if not word[j]:
                continue
            if j not in pivots:
                scale = pow(word[j], -1, modulus)
                pivots[j] = [x * scale % modulus for x in word]
                break
            scale = word[j]
            word = [(x - scale * y) % modulus for x, y in zip(word, pivots[j])]
    return len(pivots)


def verify_profile(kind, old, link, chosen):
    assert len(old) == 9
    marked = 1 << max(old).bit_length()
    all_facets = old + [marked | s for s in link]
    assert len(set(all_facets)) == len(all_facets)
    d = old[0].bit_count()
    assert all(s.bit_count() == d for s in all_facets)
    columns = list(map(boundary, all_facets))
    degrees = Counter(r for column in columns for r in column)
    assert min(degrees.values()) >= 2
    physical = [[c.get(r, 0) for c in columns] for r in sorted(degrees)]
    assert field_rank(physical, 2) == len(all_facets)
    if kind == "ternary":
        assert not chosen
        assert field_rank(physical, 3) < len(all_facets)
    else:
        assert kind == "unit"
        assert len(chosen) == len(set(chosen)) == 9
        assert not set(link).intersection(chosen)
        projected = [[c.get(r, 0) for c in columns[:9]] for r in chosen]
        assert abs(determinant(projected)) == 1
        full_minor = [[c.get(r, 0) for c in columns] for r in chosen + link]
        assert abs(determinant(full_minor)) == 1
    return d, len(all_facets) - 9 * d


def main(filenames):
    answer = {}
    for filename in filenames:
        counts, offsets = Counter(), Counter()
        with open(filename, encoding="utf-8") as source:
            for line in source:
                if line.startswith("{"):
                    receipt = json.loads(line)
                    continue
                left, middle, right = line.strip().split("|")
                label, *masks = left.split()
                d, offset = verify_profile(label, list(map(int, masks)), list(map(int, middle.split())),
                                           list(map(int, right.split())))
                counts[label] += 1
                if label == "unit":
                    offsets[offset] += 1
        assert counts["unit"] == receipt["unit_profiles"]
        assert counts["ternary"] == receipt["ternary_failures"]
        assert sum(counts.values()) == receipt["binary_candidates"]
        assert receipt["state"] == "excluded" and receipt["nonprimitive"] == 0
        answer[receipt["rank"]] = {"enumerator": receipt, "independent_certificates": dict(counts),
                                   "unit_family_offsets": dict(sorted(offsets.items()))}
    return answer


if __name__ == "__main__":
    print(json.dumps(main(sys.argv[1:]), indent=2, sort_keys=True))
