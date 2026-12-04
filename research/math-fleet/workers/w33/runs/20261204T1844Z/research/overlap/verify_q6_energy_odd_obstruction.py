"""Check the published Q6 witness and its energy obstruction to odd faces.

This does not prove the unrestricted ex(Q6,C4) upper bound. It certifies
the witness and the fixed-132-edge energy comparison used in the note.
"""

import collections
import hashlib
import itertools
import json
import pathlib
import sys


def main():
    directory = pathlib.Path(__file__).resolve().parent
    path = directory / "reference-q6-132.jsonl"
    data = path.read_bytes()
    witness = json.loads(data)
    n = 6
    size = 1 << n
    assert witness["n"] == n
    edges = {tuple(sorted(edge)) for edge in witness["edges"]}
    assert len(edges) == len(witness["edges"]) == witness["num_edges"] == 132
    neighbors = [set() for _ in range(size)]
    for x, y in edges:
        assert 0 <= x < y < size and (x ^ y).bit_count() == 1
        neighbors[x].add(y)
        neighbors[y].add(x)
    common_pairs = 0
    for x, y in itertools.combinations(range(size), 2):
        assert len(neighbors[x] & neighbors[y]) <= 1
        common_pairs += 1
    degrees = [len(adjacent) for adjacent in neighbors]
    histogram = dict(sorted(collections.Counter(degrees).items()))
    assert histogram == {4: 56, 5: 8}
    assert sum(degrees) == 264
    energy = sum(d * d for d in degrees)
    assert energy == 1096
    lower_bound = 9 * sum(degrees) - 20 * size
    assert all((d - 4) * (d - 5) >= 0 for d in range(n + 1))
    assert energy == lower_bound

    faces = collections.Counter()
    for i, j in itertools.combinations(range(n), 2):
        for x in range(size):
            if x & ((1 << i) | (1 << j)):
                continue
            corners = [x, x ^ (1 << i), x ^ (1 << i) ^ (1 << j), x ^ (1 << j)]
            bits = [tuple(sorted((corners[k], corners[(k + 1) % 4]))) in edges
                    for k in range(4)]
            count = sum(bits)
            assert count < 4
            label = str(count)
            if count == 2:
                label = "2_opposite" if bits[0] == bits[2] else "2_adjacent"
            faces[label] += 1
    assert sum(faces.values()) == 240
    defect = faces["0"] - faces["2_opposite"]
    assert defect == -4
    odd_energy = 2 * n * len(edges) - 2 * sum(faces.values())
    assert odd_energy == 1104
    assert energy == odd_energy + 2 * defect
    assert odd_energy - energy == 8
    output = {
        "command": "python w33-research/overlap/verify_q6_energy_odd_obstruction.py",
        "python": sys.version.split()[0],
        "exit_status": 0,
        "source_copy_sha256": hashlib.sha256(data).hexdigest(),
        "source_git_blob_sha1": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
        "vertices": size,
        "edges": len(edges),
        "common_neighbor_pairs_checked": common_pairs,
        "maximum_common_neighbors": max(len(neighbors[x] & neighbors[y])
                                        for x, y in itertools.combinations(range(size), 2)),
        "degree_histogram": histogram,
        "face_histogram": dict(sorted(faces.items())),
        "energy": energy,
        "universal_132_edge_energy_lower_bound": lower_bound,
        "odd_face_132_edge_energy": odd_energy,
        "energy_gap": odd_energy - energy,
        "defect": defect,
        "scope": "Witness and fixed-edge-count minimum energy checked; no unrestricted edge-optimum certificate or Lean claim.",
    }
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
