"""Encode the minimum-five lower-extension cases as one finite SAT instance."""
import argparse
from collections import Counter, defaultdict
from hashlib import file_digest, sha256
from itertools import combinations, product
from pathlib import Path
import io
import json
import tarfile

ARCHIVE_SHA = "2dce864768ffa3d01e0c28a06a50a582f4e9873b22b0e69b9e8bb6e5f8bc50e4"
MAP_SHA = "efd6f4c6fd4b2c56cf615f24765d6a8b11b67d7aded90e77a33cff5d4f3353ef"
PROFILE_COUNTS = [8, 26, 18, 98, 234, 18]
ROWS, COLS = 17, 33


def digest(path):
    with path.open("rb") as f:
        return file_digest(f, "sha256").hexdigest()


def save(path, value):
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n")


def archive_profiles(checkpoint):
    packets = json.loads((checkpoint / "packets.json").read_text())
    packet, = [p for p in packets if p["filename"] == "n33-cap-evidence.tar.xz"]
    chunks = []
    for part in packet["parts"]:
        data = (checkpoint / part["path"]).read_bytes()
        assert len(data) == part["bytes"] and sha256(data).hexdigest() == part["sha256"]
        chunks.append(data)
    data = b"".join(chunks)
    assert len(data) == packet["bytes"] == 14037648
    assert sha256(data).hexdigest() == packet["sha256"] == ARCHIVE_SHA
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:xz") as archive:
        return [json.load(archive.extractfile(f"n33-cap-evidence/data/cap-seams-{i}.json"))
                for i in range(6)]


def footprint(row, col, horiz, vert):
    return {(row + horiz, col + i) for i in range(3)} | {(row + i, col + vert) for i in range(3)}


def tile_cells():
    return {t: tuple(sorted(row * COLS + col for row, col in footprint(*t)))
            for t in product(range(ROWS - 2), range(COLS - 2), (0, 2), (0, 2))}


def profile_map(profiles, tiles):
    """Project top seam variables and cross-check all remaining placement incidences."""
    masks = defaultdict(list)
    distinct_signatures = set()
    expected_tiles = {(15, c, a, b) for c, a, b in product(range(31), (0, 2), (0, 2))}
    expected_keys = expected_tiles | {("b", c) for c in range(33)}
    source_incidence = defaultdict(set)
    # Enumerate in the original coordinates and orientation flags independently.
    for r, c, a, b in product(range(16, 31), range(31), range(2), range(2)):
        t = (r - 16, c, 2*a, 2*b)
        for dr, dc in product(range(3), repeat=2):
            if dr == 2*a or dc == 2*b:
                source_incidence[r+dr, c+dc].add(t)
    assert len(tiles) == 1860
    for case, record in enumerate(profiles):
        keys = list(map(tuple, record["key_order"]))
        assert record["case"] == case and len(record["raw_profiles"]) == PROFILE_COUNTS[case]
        assert len(keys) == len(expected_keys) == 157 and set(keys) == expected_keys
        for index, active in enumerate(record["raw_profiles"]):
            assert all(isinstance(k, int) and 0 <= k < 157 for k in active)
            assert len(set(active)) == len(active)
            signature = frozenset(keys[k] for k in active)
            assert signature not in distinct_signatures
            distinct_signatures.add(signature)
            mask = 0
            incompatible = set()
            for key in signature:
                if key[0] == "b":
                    cells = {(16, key[1])}
                    local = [key[1]]
                else:
                    r, c, a, b = key
                    cells = footprint(r, c, a, b)
                    # Any row-15 tile occupies the vertical column in row 16.
                    # In row 17 it occupies either its horizontal arm or only its vertical column.
                    local = [c+b] + ([33+c+j for j in range(3)] if a == 2 else [33+c+b])
                for bit in local:
                    assert (mask >> bit) & 1 == 0
                    mask |= 1 << bit
                for point in cells:
                    incompatible.update(source_incidence[point])
            blocked = {i for i in range(66) if (mask >> i) & 1}
            from_mask = {t for t, cells in tiles.items() if any(i in blocked for i in cells)}
            assert from_mask == incompatible
            masks[mask].append((case, index))
    masks = dict(sorted(masks.items()))
    table = "".join(f"{mask:017x} " + ",".join(f"{a}:{b}" for a,b in refs) + "\n"
                    for mask, refs in masks.items())
    assert len(distinct_signatures) == 402 and len(masks) == 299
    assert Counter(map(len, masks.values())) == {1:234, 2:50, 4:13, 8:2}
    assert sha256(table.encode()).hexdigest() == MAP_SHA
    return masks, table


class Formula:
    def __init__(self):
        self.nvars = 0
        self.clauses = []

    def variables(self, n):
        start = self.nvars + 1
        self.nvars += n
        return list(range(start, start + n))

    def at_most(self, literals, cap):
        # Prefix counters: the jth previous true input forces bit j-1.
        previous = []
        for lit in literals:
            row = self.variables(cap)
            self.clauses.append([-lit, row[0]])
            if previous:
                self.clauses.extend([-a, b] for a, b in zip(previous, row))
                self.clauses.extend([-lit, -a, b] for a, b in zip(previous, row[1:]))
                self.clauses.append([-lit, -previous[-1]])
            previous = row

    def write(self, path):
        with path.open("w", encoding="ascii", newline="\n") as f:
            f.write(f"p cnf {self.nvars} {len(self.clauses)}\n")
            for clause in self.clauses:
                f.write(" ".join(map(str, clause)) + " 0\n")


def combined_formula(masks, tiles):
    f = Formula()
    tile_vars = dict(zip(tiles, f.variables(len(tiles))))
    hole_vars = f.variables(ROWS * COLS)
    blocked_vars = f.variables(2 * COLS)
    selector_vars = dict(zip(masks, f.variables(len(masks))))
    incident = [[] for _ in hole_vars]
    for tile, cells in tiles.items():
        for cell in cells:
            incident[cell].append(tile_vars[tile])
    # Every cell has exactly one explanation: a residual tile, a hole or pre-coverage.
    for cell, tile_choices in enumerate(incident):
        choices = tile_choices + [hole_vars[cell]]
        if cell < len(blocked_vars):
            choices.append(blocked_vars[cell])
        f.clauses.append(choices)
        f.clauses.extend([-a, -b] for a, b in combinations(choices, 2))
    f.clauses.append(list(selector_vars.values()))
    f.at_most(list(selector_vars.values()), 1)
    for mask, selector in selector_vars.items():
        for cell, var in enumerate(blocked_vars):
            f.clauses.append([-selector, var if (mask >> cell) & 1 else -var])
    f.at_most(hole_vars, 9)
    return f, tile_vars, hole_vars, selector_vars


def build(checkpoint, output):
    output.mkdir(parents=True, exist_ok=True)
    tiles = tile_cells()
    masks, table = profile_map(archive_profiles(checkpoint), tiles)
    (output / "interfaces.tsv").write_text(table)
    formula, ts, hs, ss = combined_formula(masks, tiles)
    cnf = output / "m5-lower.cnf"
    formula.write(cnf)
    info = {"scope":"minimum-cap-five lower rectangle only", "root_solved":False,
            "archive_sha256":ARCHIVE_SHA, "mapping_sha256":MAP_SHA,
            "input_profiles":402, "interfaces":len(masks), "max_lower_holes":9,
            "blocked_cell_counts":dict(sorted(Counter(m.bit_count() for m in masks).items())),
            "merge_multiplicities":dict(sorted(Counter(map(len,masks.values())).items())),
            "physical_placements":len(tiles), "variables":formula.nvars,
            "clauses":len(formula.clauses), "cnf_sha256":digest(cnf),
            "candidate_incidence_comparisons":len(tiles) * 402}
    save(output / "m5-input.json", info)
    return cnf, tiles, masks, ts, hs, ss


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--checkpoint", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    build(args.checkpoint, args.output)
