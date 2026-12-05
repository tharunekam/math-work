"""Verify listed representatives under all 32 translations and 120 axis permutations.

The input has three whitespace-separated fields per data line:
edge count, hexadecimal mask, and claimed orbit size. Bit 16*i+k
is the direction-i edge whose lower endpoint has i-th bit zero and
whose remaining coordinates, in increasing index order, encode k.
Full enumeration of unseen graphs belongs to the catalog producer.
"""

import argparse
from collections import Counter
import gzip
import hashlib
from itertools import combinations, permutations
import json
from pathlib import Path
import re


AXES = tuple(range(5))
EDGES = tuple(
    (x, x | (1 << i))
    for i in AXES
    for x in range(32)
    if not x & (1 << i)
)
EDGE_ID = {edge: index for index, edge in enumerate(EDGES)}


def faces():
    result = []
    for i, j in combinations(AXES, 2):
        for x in range(32):
            y, z = x | (1 << i), x | (1 << j)
            if x in (y, z):
                continue
            w = y | z
            sides = [(x, y), (x, z), (y, w), (z, w)]
            result.append(sum(1 << EDGE_ID[side] for side in sides))
    return tuple(result)


def byte_action(vertices):
    """Map chunks of eight edge bits through a literal vertex bijection."""
    image = [EDGE_ID[tuple(sorted((vertices[x], vertices[y])))] for x, y in EDGES]
    if len(set(image)) != len(EDGES):
        raise RuntimeError("vertex action does not permute the 80 edges")
    chunks = []
    for start in range(0, 80, 8):
        table = [0] * 256
        for byte in range(1, 256):
            lowest = byte & -byte
            destination = image[start + lowest.bit_length() - 1]
            table[byte] = table[byte ^ lowest] | (1 << destination)
        chunks.append(table)
    return chunks


def apply_action(action, chunks):
    return sum(table[byte] for table, byte in zip(action, chunks))


class CubeActions:
    def __init__(self):
        self.translations = [byte_action([x ^ t for x in range(32)]) for t in range(32)]
        self.permutations = {}
        for order in permutations(AXES):
            vertices = [
                sum(((x >> old) & 1) << new for new, old in enumerate(order))
                for x in range(32)
            ]
            self.permutations[order] = byte_action(vertices)

    def orbit(self, mask):
        """Return an orbit identifier and size by counting actual images.

        Normalize the ordered directional edge counts before minimizing the
        edge mask. Each mask attaining that minimum has exactly |Stab| preimages
        in Aut(Q5), all of whose permutations pass the count normalization.
        """
        chunks = mask.to_bytes(10, "little")
        counts = tuple(((mask >> (16 * i)) & 0xffff).bit_count() for i in AXES)
        normalized = tuple(sorted(counts))
        translated = [apply_action(action, chunks).to_bytes(10, "little")
                      for action in self.translations]
        minimum = 1 << 80
        multiplicity = 0
        for order, action in self.permutations.items():
            if tuple(counts[i] for i in order) != normalized:
                continue
            for candidate in translated:
                image = apply_action(action, candidate)
                if image < minimum:
                    minimum, multiplicity = image, 1
                elif image == minimum:
                    multiplicity += 1
        group_size = len(self.translations) * len(self.permutations)
        if not multiplicity or group_size % multiplicity:
            raise RuntimeError("invalid stabilizer count")
        return minimum, group_size // multiplicity


def verify(data):
    actions = CubeActions()
    squares = faces()
    if len(set(squares)) != 80:
        raise RuntimeError("Q5 must have 80 coordinate squares")
    seen = {}
    sizes = {}
    for number, raw in enumerate(data.decode("ascii").splitlines(), 1):
        line = raw.partition("#")[0].strip()
        if not line:
            continue
        fields = line.split()
        if len(fields) != 3 or not re.fullmatch(r"(?:0[xX])?[0-9A-Fa-f]+", fields[1]):
            raise ValueError(f"line {number}: expected size, hexadecimal mask, orbit size")
        size, mask, expected = int(fields[0]), int(fields[1], 16), int(fields[2])
        if mask.bit_length() > 80 or size != mask.bit_count():
            raise ValueError(f"line {number}: invalid 80-bit mask or edge count")
        histogram = Counter((mask & face).bit_count() for face in squares)
        if histogram[4]:
            raise ValueError(f"line {number}: contains {histogram[4]} filled squares")
        canonical, actual = actions.orbit(mask)
        if actual != expected:
            raise ValueError(f"line {number}: orbit size {actual}, claimed {expected}")
        if canonical in seen:
            raise ValueError(f"line {number}: same cube orbit as line {seen[canonical]}")
        seen[canonical] = number
        row = sizes.setdefault(size, {
            "representatives": 0, "labeled_graphs": 0,
            "representatives_by_empty_faces": Counter(),
            "labeled_graphs_by_empty_faces": Counter(),
            "labeled_face_counts_by_retained_sides": [0] * 5,
        })
        row["representatives"] += 1
        row["labeled_graphs"] += actual
        row["representatives_by_empty_faces"][histogram[0]] += 1
        row["labeled_graphs_by_empty_faces"][histogram[0]] += actual
        for k in range(5):
            row["labeled_face_counts_by_retained_sides"][k] += actual * histogram[k]
    if not seen:
        raise ValueError("catalog contains no representatives")
    return {"catalog_sha256": hashlib.sha256(data).hexdigest(),
            "cube_dimension": 5, "group_order": 3840,
            "by_edge_count": sizes}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalog", nargs="?", type=Path,
                        default=Path(__file__).with_name("q5_dense_reps.txt"))
    args = parser.parse_args()
    try:
        encoded = args.catalog.read_bytes()
        data = gzip.decompress(encoded) if encoded.startswith(b"\x1f\x8b") else encoded
        report = verify(data)
    except (OSError, EOFError, ValueError) as error:
        parser.exit(1, f"{error}\n")
    print(json.dumps(report, indent=2, sort_keys=True))
