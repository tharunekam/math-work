"""Independently check a finite PG(6,3) cap-extension proof using only Python."""
import argparse
import base64
import hashlib
import json
import struct
from collections import Counter
from itertools import combinations
from pathlib import Path


POINTS = 2187
COORD = [tuple(n // 3**i % 3 for i in range(7)) for n in range(POINTS)]


def number(vector):
    return sum(a * 3**i for i, a in enumerate(vector))


OPPOSITE = [number([(-a) % 3 for a in x]) for x in COORD]
PROJECTIVE = {n for n in range(1, POINTS) if n < OPPOSITE[n]}


def other_points(x, y):
    u, v = COORD[x], COORD[y]
    signs = (number([(a + t * b) % 3 for a, b in zip(u, v)]) for t in (1, 2))
    return tuple(min(n, OPPOSITE[n]) for n in signs)


def initial(required):
    if len(set(required)) != len(required) or not set(required) <= PROJECTIVE:
        raise ValueError("Invalid required projective coordinates")
    unavailable = set(required)
    seed = set(required)
    for x, y in combinations(required, 2):
        line = other_points(x, y)
        if seed.intersection(line):
            raise ValueError("Three required points are collinear")
        unavailable.update(line)
    return sorted(PROJECTIVE - unavailable)


def checked_bytes(data, size, digest):
    if len(data) != size or hashlib.sha256(data).hexdigest() != digest:
        raise ValueError("Certificate digest mismatch")
    return data


def tree_bytes(root, receipt):
    chunks = []
    for part in receipt.get("preorder_shards", []):
        filename = part["file"]
        if Path(filename).name != filename:
            raise ValueError("Invalid proof shard filename")
        shard = json.loads((root / filename).read_text())
        data = base64.b64decode(shard["preorder_base64"], validate=True)
        chunks.append(checked_bytes(data, part["bytes"], part["sha256"]))
    data = b"".join(chunks) if chunks else base64.b64decode(receipt["preorder_base64"], validate=True)
    return checked_bytes(data, receipt["preorder_raw_bytes"], receipt["preorder_sha256"])


def verify_tree(root, receipt):
    raw = tree_bytes(root, receipt)
    seed, target = receipt["required"], receipt["target"]
    available = initial(seed)
    # Only pairs of initially available points can occur in a branch partition.
    # Precompute both other projective points on each such line in physical coordinates.
    N = len(available)
    other = [[None] * N for _ in available]
    for i, j in combinations(range(N), 2):
        other[i][j] = other[j][i] = other_points(available[i], available[j])
    required = set(seed)
    pos = nodes = edges = leaves = branch_edges = deepest = 0

    def clash(i, j):
        x, y = other[i][j]
        return x in required or y in required

    def read_node(pending, selected):
        nonlocal pos, nodes, edges, leaves, branch_edges, deepest
        nodes += 1
        where, n = struct.unpack_from("<HH", raw, pos)
        pos += 4
        if where - 1 != selected or n != len(pending):
            raise ValueError("Preorder node does not match the inferred branch")
        size = (n + 7) // 8
        ends = int.from_bytes(raw[pos:pos + size], "little")
        pos += size
        if ends >> n or n and not (ends >> (n - 1) & 1):
            raise ValueError("Invalid class boundaries")
        code = "B" if n <= 256 else "H"
        indexes = struct.unpack_from(f"<{n}{code}", raw, pos)
        pos += n * struct.calcsize(code)
        if set(indexes) != set(range(n)):
            raise ValueError("The encoded ordering is not a permutation")
        ordered = [pending[j] for j in indexes]
        first = 0
        groups = []
        for j in range(n):
            if ends >> j & 1:
                group = ordered[first:j + 1]
                for x, y in combinations(group, 2):
                    if not clash(x, y):
                        raise ValueError("A claimed clique pair has no required point on its line")
                    edges += 1
                groups.append(group)
                first = j + 1
        k = len(required)
        deepest = max(deepest, k)
        if k >= target:
            raise ValueError("Found a cap attaining the excluded target")
        if k + len(groups) < target:
            leaves += 1
            return
        # Any admissible extension has a unique last point in this ordering.
        # Its group index bounds how many distinct groups that extension can meet.
        position = n
        for group_index in reversed(range(len(groups))):
            if k + group_index + 1 < target:
                break
            for chosen in reversed(groups[group_index]):
                position -= 1
                following = sorted(z for z in ordered[:position] if not clash(chosen, z))
                label = available[chosen]
                required.add(label)
                branch_edges += 1
                read_node(following, label)
                required.remove(label)

    read_node(list(range(N)), -1)
    if pos != len(raw):
        raise ValueError("Unused bytes after the final branch")
    result = dict(required_points=len(seed), optional_points=N, target_excluded=target,
                  upper_bound=target-1, proof_nodes=nodes, last_point_branches=branch_edges,
                  clique_capacity_leaves=leaves, verified_clique_edges=edges, largest_forced_set=deepest)
    if result != receipt["verified"]:
        raise ValueError("Reconstructed counts differ from the published receipt")
    return result


def verify_positive(receipt):
    seed, cap = receipt["required"], receipt["points"]
    if not set(seed) <= set(cap):
        raise ValueError("Missing required point")
    free = initial(cap)
    counts = Counter(p for x, y in combinations(cap, 2) for p in other_points(x, y))
    result = dict(base_points=len(seed), cap_size=len(cap), complete=not free,
                  secant_lines=len(cap)*(len(cap)-1)//2, optional_points_after_secants=len(free),
                  points_on_secants_outside_cap=len(counts),
                  secant_count_histogram={str(k): n for k, n in sorted(Counter(counts.values()).items())})
    if result != receipt["verified"]:
        raise ValueError("Positive cap counts differ")
    return result


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("receipt", type=Path)
    filename = args.parse_args().receipt
    receipt = json.loads(filename.read_text())
    checker = verify_positive(receipt) if "points" in receipt else verify_tree(filename.parent, receipt)
    print(json.dumps(checker, sort_keys=True))


if __name__ == "__main__":
    main()
