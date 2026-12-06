"""Independent audit of projected ray certificates for B3 interval exchanges."""

import argparse
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import gcd
from pathlib import Path
import json


SIGNS = (1, 1, 1, 1, -1, -1, -1, -1)
FACES = (range(4), range(4, 8))
SITES = [(a, b, c) for same, opposite in (FACES, FACES[::-1])
         for a, b in combinations(same, 2) for c in opposite]
original_sites = set(SITES)
SITES += [(a, b, c) for a, b in combinations(range(8), 2) for c in range(8)
          if c not in (a, b) and (a, b, c) not in original_sites]
assert len(SITES) == len(set(SITES)) == 168


def signature(coefficients):
    # Multiplying componentwise by SIGNS makes the seed the constant vector.
    signed = [a*b for a, b in zip(coefficients, SIGNS)]
    return tuple(v-signed[0] for v in signed[1:])


def mark(label):
    if label < 8:
        return signature(tuple(int(i == label) for i in range(8)))
    a, b, c = SITES[label-8]
    return signature(tuple(int(i == a)+int(i == b)-int(i == c) for i in range(8)))


MARKS = tuple(mark(label) for label in range(8 + len(SITES)))


def primitive(q):
    divisor = gcd(*q)
    if not divisor:
        return None
    if next(value for value in q if value) < 0:
        divisor = -divisor
    return tuple(value//divisor for value in q)


def quotient_norm(q):
    coordinates = (0,) + q
    return min(sum(abs(x-k) for x in coordinates)
               for k in range(min(coordinates), max(coordinates)+1))


@lru_cache(maxsize=150000)
def possible_ray(q, outside):
    ray = primitive(q)
    if ray is None:
        return None
    # When an outside coefficient is present it can have magnitude one.
    best = quotient_norm(q if outside else ray)
    return ray if best+outside > 6 else None


def collision_rays(word, template, survivors):
    left = [i for i, face in enumerate(word) if face == 'L']
    right = [i for i, face in enumerate(word) if face == 'R']
    rank = left + right
    assert len(template) == len(set(template)) == 9
    assert all(0 <= label < len(MARKS) for label in template)
    assert sum(label < 8 for label in template) == 4
    for label in template:
        if label < 8:
            continue
        a, b, c = SITES[label-8]
        assert min(rank[a], rank[b]) < rank[c] < max(rank[a], rank[b])
    # Every single difference of the template has balanced order at most two.
    for i, j in combinations(template, 2):
        assert quotient_norm(tuple(x-y for x, y in zip(MARKS[i], MARKS[j]))) <= 4

    # A 3-tuple has 0..3 internal symbols; all other slots can be fresh
    # outside labels, different on the two sides. We use the maximum number
    # of outside slots, which also covers every shorter collision.
    records = []
    pure_triples = set()
    for count in range(4):
        for bag in combinations_with_replacement(template, count):
            mask = sum(1 << j for j in set(bag))
            coord = tuple(sum(MARKS[j][i] for j in bag) for i in range(7))
            records.append((mask, coord, 3-count))
            if count == 3:
                assert coord not in pure_triples
                pure_triples.add(coord)
    out = set()
    if survivors == set():
        return out
    for (mask, u, blanks), (mask2, v, blanks2) in combinations(records, 2):
        if mask & mask2 or (mask | mask2) < 256:
            continue
        ray = possible_ray(tuple(x-y for x, y in zip(u, v)), blanks+blanks2)
        if ray is not None and (survivors is None or ray in survivors):
            out.add(ray)
    return out


def audit_record(record, partial):
    word = record["word"]
    counts = []
    intersection = None
    for template in record["templates"]:
        intersection = collision_rays(word, template, intersection)
        counts.append(len(intersection))
    assert intersection is not None
    expected = record.get("remaining_core", 0) if partial else 0
    assert len(intersection) == expected, (word, counts, sorted(intersection)[:5])
    print(word, counts, flush=True)
    return not intersection


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("--partial", action="store_true",
                        help="audit a partial manifest against its reported remaining_core counts")
    args = parser.parse_args()
    data = args.manifest.read_text()
    try:
        rows = json.loads(data)
    except json.JSONDecodeError:
        rows = [json.loads(line) for line in data.splitlines() if line.strip()]
    if isinstance(rows, dict):
        if "word" in rows:
            rows = [rows]
        else:
            rows = rows["records"]
    words = set()
    for left in combinations(range(8), 4):
        word = ''.join('L' if i in left else 'R' for i in range(8))
        prefixes = [2 * word[:k].count('L')-k for k in range(1, 8)]
        if left[0] == 0 and min(prefixes) < 0 < max(prefixes):
            words.add(word)
    supplied = {row["word"] for row in rows}
    assert len(supplied) == len(rows) and supplied <= words
    if not args.partial:
        assert supplied == words and len(words) == 21
    empty = 0
    for row in rows:
        empty += audit_record(row, args.partial)
    print(f"Empty projected intersection in {empty} of {len(rows)} tested order types.")


if __name__ == '__main__':
    main()
