#!/usr/bin/env python3
"""Replay the archived corner-incidence clauses directly from physical Lean Slot coordinates."""
import argparse
from collections import Counter, defaultdict
import csv
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import tarfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "hosted-lean-bridges-v12"
ARCHIVE = ROOT / "c3333-catalog-review/certificate-bundle.tar.gz"
MAP = ROOT / "c3333-concrete-encoding-review/tile-map.csv"
HOLES = ROOT / "c3333-concrete-encoding-review/hole-map.csv"
PINS = {
    LEAN / "reference/pinned-statement.lean": "25bfbaabd622fca54b35b71a17311b81a8c59ce21db9e8dc1223b03ecd8c99f5",
    LEAN / "derived/Geometry35.lean": "9a16f0da93d20fb2c068d88391e34da84ddad9b6040b1166c40b8cfdb44d915e",
    LEAN / "derived/Encoding35.lean": "8d9eb7354e12068395c51555c70e260463224f36507d3bd782bcdcc6c8df58d8",
    LEAN / "derived/ConcreteCatalog35Review.lean": "8705d5abad67593147198062226e8e70af445e9288d49b9aeb27714f11483a28",
    MAP: "437fd8027905f632e959c2a80dd98d16c2e34790af60733e055c557b29f20ffc",
    HOLES: "022152a940be1545ab9c094a9e22dda4210a7f0c31fd9f46212058c78b4f299c",
    ARCHIVE: "aae7185f798d5be46e24f148c8d2940bc980be5f2a87d76aca851d80163e9612",
}
CNF_SHA = "7d5c1d906c5c7a182821534c47fc328ffa2ba27d4eaa4f2d187df9b41cf47839"
PREFIX_SHA = "8dbeff51751629c9336a7547a12834d595c3d2e1217b42197e5dac66b9c92fa2"
NW = set(product(range(17), repeat=2))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    result = sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(65536), b""):
            result.update(chunk)
    return result.hexdigest()


def q0_csv(path):
    with path.open(newline="") as stream:
        return [r for r in csv.DictReader(stream) if r["quadrant"] == "0"]


def crosswalk():
    """One-based corner ID is the retained rank in Lean allSlots order."""
    old = {(int(x["row"]), int(x["column"]), int(x["row_arm_bit"]),
            int(x["column_arm_bit"])): x for x in q0_csv(MAP)}
    require(len(old) == 1152, "existing q0 slot inventory")
    unique, records, cover = set(), [], defaultdict(list)
    for code, slot in enumerate(product(range(33), range(33), range(2), range(2))):
        i, j, a, b = slot
        require(code == (((i*33 + j)*2 + a)*2 + b), "slot code")
        # vCells is the union of the horizontal and vertical three-cell arms.
        cells = frozenset({(i+2*a, j+k) for k in range(3)} |
                          {(i+k, j+2*b) for k in range(3)})
        require(len(cells) == 5 and cells not in unique, "non-unique physical footprint")
        unique.add(cells)
        if cells.isdisjoint(NW):
            continue
        local_id = len(records) + 1
        previous = old.pop(slot)
        require(int(previous["slot_code_zero_based"]) == code, "global slot rank")
        shared = any(r == 17 or c == 17 for r, c in cells)
        require(previous["kind"] == ("shared" if shared else "internal"), "q0 shared classification")
        records.append({"local_tile_id":local_id, "slot":list(slot), "slot_code":code,
                        "cells":[list(p) for p in sorted(cells)], "complete_c3333_id":int(previous["complete_id"]),
                        "quadrant_catalog_position":int(previous["catalog_position_zero_based"])})
        for point in cells:
            cover[point].append(local_id)
    require(len(unique) == 4356 and len(records) == 1152 and not old, "exhaustive corner map")
    require(len({r["complete_c3333_id"] for r in records}) == 1152, "q0 DIMACS ID collision")
    require({r["quadrant_catalog_position"] for r in records} == set(range(1152)), "q0 catalog index collision")
    hole_map = {}
    for row in q0_csv(HOLES):
        r, c = int(row["row"]), int(row["column"])
        rank = 17*r + c
        require((r,c) in NW and rank == int(row["region_position_zero_based"]), "q0 hole rank")
        require(int(row["complete_id"]) == 12159 + rank, "q0 hole ID")
        hole_map[(r,c)] = 1153 + rank
    require(set(hole_map) == NW and set(hole_map.values()) == set(range(1153,1442)), "local hole ID range")
    return records, cover, hole_map


def verify():
    for path, pin in PINS.items():
        require(digest(path) == pin, "unrecognized input " + str(path))
    records, cover, holes = crosswalk()
    inside, outside = set(), set()
    for pt, ids in cover.items():
        (inside if pt in NW else outside).update(combinations(ids, 2))
    only_outside = outside - inside
    require(only_outside, "no exterior-only collision")
    witness = min(only_outside)
    selected = set(witness)
    # A discriminating assignment: choose two tiles disjoint inside the corner,
    # mark exactly the uncovered NW cells as holes, then evaluate the actual bytes.
    uncovered_holes = {hole for pt, hole in holes.items() if selected.isdisjoint(cover[pt])}
    selected.update(uncovered_holes)
    counts = Counter()
    bad, witness_rows = [], []
    prefix, complete, prefix_bytes = sha256(), sha256(), 0
    with tarfile.open(ARCHIVE, "r|gz") as archive:
        member = next(m for m in archive if m.name == "catalog-proof.cnf")
        require(member.isfile() and member.size == 722828, "archived CNF member")
        stream = archive.extractfile(member)
        header = stream.readline()
        require(header == b"p cnf 2308 56519\n", "CNF header")
        complete.update(header)
        def match(row, kind, pt):
            nonlocal prefix_bytes
            actual = stream.readline()
            number = sum(counts.values()) + 1
            encoded = (" ".join(map(str, row)) + " 0\n").encode("ascii")
            require(actual == encoded, f"clause {number}, cell {pt}, category {kind}")
            complete.update(actual)
            prefix.update(actual)
            prefix_bytes += len(actual)
            counts[kind] += 1
            literals = tuple(map(int, actual.split()[:-1]))
            if not any((abs(lit) in selected) == (lit > 0) for lit in literals):
                bad.append(number)
            if literals == tuple(-v for v in witness):
                witness_rows.append({"clause":number, "cell":list(pt)})
        for point in sorted(cover):
            choices = cover[point]
            if point in NW:
                choices = [*choices, holes[point]]
                match(choices, "nw_coverage", point)
            for a, b in combinations(choices, 2):
                kind = ("exterior_tile_tile" if point not in NW else
                        "nw_tile_hole" if b == holes[point] else "nw_tile_tile")
                match((-a, -b), kind, point)
        # The file digest covers the untouched counter and blocker suffix too.
        following = stream.readline()
        require(following == b"-1153 1442 0\n", "incidence/counter boundary")
        complete.update(following)
        rest = 1
        for line in stream:
            complete.update(line)
            rest += 1
    require(sum(counts.values()) == 53840 and rest == 2679, "prefix/suffix length")
    require(prefix.hexdigest() == PREFIX_SHA and complete.hexdigest() == CNF_SHA, "DIMACS byte digest")
    require(bad == [r["clause"] for r in witness_rows] and all(tuple(r["cell"]) not in NW for r in witness_rows),
            "outside-only witness failed a different set of rows")
    map_hash = sha256()
    for rec in records:
        map_hash.update((json.dumps(rec,separators=(",",":"))+"\n").encode())
    return {"kind":"finite physical Slot to standalone corner incidence replay",
            "pinned_files":{str(path.relative_to(ROOT)):pin for path,pin in PINS.items()},
            "cnf_member":"catalog-proof.cnf","member_sha256":complete.hexdigest(),"member_bytes":member.size,
            "header":header.decode().strip(),"prefix_rows_one_based":[1,53840],"prefix_bytes":prefix_bytes,
            "prefix_sha256":prefix.hexdigest(),"physical_slots":4356,"selected_local_tile_ids":[1,1152],
            "five_cell_footprints":len(records),"nw_hole_ids":[1153,1441],"q0_complete_hole_ids":[12159,12447],
            "crosswalk_jsonl_sha256":map_hash.hexdigest(),"cells_in_union_of_retained_footprints":len(cover),"nw_cells":len(NW),
            "full_footprint_cells_outside_nw":len(set(cover)-NW),"wholly_inside_tiles":sum(all(tuple(pt) in NW for pt in rec["cells"]) for rec in records),
            "boundary_crossing_tiles":sum(any(tuple(pt) not in NW for pt in rec["cells"]) for rec in records),"clause_occurrences":dict(sorted(counts.items())),
            "distinct_colliding_tile_pairs":len(inside|outside),"distinct_pairs_sharing_nw":len(inside),
            "distinct_pairs_sharing_exterior":len(outside),"distinct_pairs_sharing_exterior_only":len(only_outside),
            "distinct_pairs_sharing_both":len(inside&outside),"outside_only_witness":{"tile_ids":list(witness),
                "crosswalk_rows":[records[n-1] for n in witness],"only_false_incidence_clauses":witness_rows},
            "coverage":"All retained legal full footprints, all one-based local tile IDs, all 289 local hole IDs, and every literal and line in the 53,840-clause prefix.",
            "verification":"Python comparison to actual saved DIMACS bytes under a direct transcription of pinned vCells and Slot.",
            "new_lean_proof":False,"solver_executed":False,"official_checked":False,"full_root_accepted":False,"publication_ready":False}, records


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    group = cli.add_mutually_exclusive_group()
    group.add_argument("--tile-id", type=int, choices=range(1,1153), metavar="1..1152")
    group.add_argument("--crosswalk-jsonl", action="store_true", help="Print every verified local tile ID, Lean slot, full footprint and q0 ID")
    args = cli.parse_args()
    result, records = verify()
    if args.crosswalk_jsonl:
        for record in records:
            print(json.dumps(record,separators=(",",":")))
    else:
        print(json.dumps(result if args.tile_id is None else records[args.tile_id-1],indent=2))
