"""Check Q6 canonical masks and the partition of the supplied marked triples.

The orbit traversal uses the six vertex involutions given by flipping bit
zero and swapping each adjacent pair of coordinates. Adjacent swaps generate
all coordinate permutations; conjugating the bit-zero flip supplies every
translation. The resulting group on the cube has order 64 * 6! = 46080.
"""

from argparse import ArgumentParser
from collections import Counter
import hashlib
from itertools import combinations
import json
from pathlib import Path


def edges(n):
    return [(x, x | (1 << i)) for i in range(n)
            for x in range(1 << n) if not x & (1 << i)]


EDGES = edges(6)
INDEX = {e: i for i, e in enumerate(EDGES)}
Q5_EDGES = edges(5)


def generators():
    maps = [[x ^ 1 for x in range(64)]]
    for i in range(5):
        moved = []
        for x in range(64):
            swap = ((x >> i) ^ (x >> (i + 1))) & 1
            moved.append(x ^ ((3 * swap) << i))
        maps.append(moved)
    actions = []
    for vertices in maps:
        destinations = [INDEX[tuple(sorted((vertices[x], vertices[y])))] for x, y in EDGES]
        swaps = {}
        for i, j in enumerate(destinations):
            if destinations[j] != i:
                raise RuntimeError("generator failed the involution check")
            if i < j:
                swaps[j-i] = swaps.get(j-i, 0) | (1 << i)
        actions.append(tuple(swaps.items()))
    return actions


def orbit(start, actions):
    seen = {start}
    stack = [start]
    while stack:
        graph = stack.pop()
        for swaps in actions:
            image = graph
            # Simultaneous transpositions with different shifts have disjoint support.
            for distance, lower in swaps:
                difference = (image ^ (image >> distance)) & lower
                image ^= difference | (difference << distance)
            if image not in seen:
                seen.add(image)
                stack.append(image)
    return seen


def join_layers(fields):
    if len(fields) != 3 or [len(s) for s in fields] != [20, 20, 8]:
        raise ValueError("expected two 80-bit layers and one 32-bit crossing-site mask")
    lower, upper, sites = (int(s, 16) for s in fields)
    if min(lower, upper, sites) < 0:
        raise ValueError("negative binary mask")
    mask = 0
    for i, (x, y) in enumerate(Q5_EDGES):
        if lower >> i & 1:
            mask |= 1 << INDEX[(x, y)]
        if upper >> i & 1:
            mask |= 1 << INDEX[(x + 32, y + 32)]
    for x in range(32):
        if sites >> x & 1:
            mask |= 1 << INDEX[(x, x + 32)]
    return mask


def masks_for_statistics():
    faces = []
    for i, j in combinations(range(6), 2):
        for x in range(64):
            if x & ((1 << i) | (1 << j)):
                continue
            y, z = x | (1 << i), x | (1 << j)
            w = y | z
            faces.append(sum(1 << INDEX[edge] for edge in [(x, y), (x, z), (y, w), (z, w)]))
    stars = [sum(1 << i for i, e in enumerate(EDGES) if x in e) for x in range(64)]
    axes = [sum(1 << i for i, (x, y) in enumerate(EDGES) if x ^ y == 1 << axis)
            for axis in range(6)]
    if len(set(faces)) != 240 or any(s.bit_count() != 6 for s in stars):
        raise RuntimeError("invalid Q6 incidence data")
    return faces, stars, axes


def statistics(mask, incidence):
    faces, stars, axes = incidence
    face = Counter((mask & f).bit_count() for f in faces)
    degree = Counter((mask & s).bit_count() for s in stars)
    return ([face[j] for j in range(5)], [degree[j] for j in range(7)],
            sorted((mask & a).bit_count() for a in axes))


def lines(data):
    for number, line in enumerate(data.decode("ascii").splitlines(), 1):
        fields = line.partition("#")[0].split()
        if fields:
            yield number, fields


def update_histogram(table, values, size):
    key = " ".join(map(str, values))
    entry = table.setdefault(key, {"orbits": 0, "labeled": 0})
    entry["orbits"] += 1
    entry["labeled"] += size


def verify(raw, catalog):
    actions = generators()
    incidence = masks_for_statistics()
    remaining = set()
    for number, fields in lines(raw):
        mask = join_layers(fields)
        if mask in remaining or mask.bit_count() != 132:
            raise ValueError(f"raw line {number}: duplicate graph or wrong edge count")
        remaining.add(mask)
    if not remaining:
        raise ValueError("no marked graphs")
    marked = len(remaining)
    representatives = set()
    sizes, face_counts, degree_counts, direction_counts = {}, {}, {}, {}
    matches_per_class = Counter()
    labeled = 0
    for number, fields in lines(catalog):
        if len(fields) != 20 or len(fields[0]) != 48:
            raise ValueError(f"class line {number}: malformed class record")
        rep, expected = int(fields[0], 16), int(fields[1])
        if rep < 0 or rep.bit_count() != 132 or rep in representatives:
            raise ValueError(f"class line {number}: invalid or repeated representative")
        actual = statistics(rep, incidence)
        if [int(s) for s in fields[2:]] != sum(actual, []):
            raise ValueError(f"class line {number}: incorrect face, degree or direction counts")
        if actual[0][4]:
            raise ValueError(f"class line {number}: a square has four retained edges")
        images = orbit(rep, actions)
        if min(images) != rep or len(images) != expected or 46080 % expected:
            raise ValueError(f"class line {number}: incorrect canonical mask or orbit size")
        matched = remaining.intersection(images)
        if not matched:
            raise ValueError(f"class line {number}: no corresponding unused marked input")
        remaining.difference_update(matched)
        representatives.add(rep)
        matches_per_class[len(matched)] += 1
        labeled += expected
        update_histogram(sizes, [expected], expected)
        for table, values in zip((face_counts, degree_counts, direction_counts), actual):
            update_histogram(table, values, expected)
    if remaining:
        raise ValueError(f"{len(remaining)} marked graphs have no listed class")
    return {
        "raw_sha256": hashlib.sha256(raw).hexdigest(),
        "classes_sha256": hashlib.sha256(catalog).hexdigest(),
        "marked_graphs": marked, "orbits": len(representatives), "labeled_graphs": labeled,
        "classes_by_marked_input_count": matches_per_class, "by_orbit_size": sizes,
        "by_face_histogram": face_counts, "by_degree_histogram": degree_counts,
        "by_direction_counts": direction_counts,
    }


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("raw", type=Path, nargs="?",
                        default=Path(__file__).with_name("q6_132_raw.txt"))
    parser.add_argument("classes", type=Path, nargs="?",
                        default=Path(__file__).with_name("q6_132_classes.txt"))
    args = parser.parse_args()
    try:
        result = verify(args.raw.read_bytes(), args.classes.read_bytes())
    except (OSError, ValueError) as error:
        parser.exit(1, f"{error}\n")
    print(json.dumps(result, indent=2, sort_keys=True))
