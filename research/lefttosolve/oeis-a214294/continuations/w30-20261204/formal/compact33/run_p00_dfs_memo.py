"""Reproduce and validate the bounded p00 geometric memoization pilot."""
import argparse
import hashlib
import itertools
import json
from pathlib import Path
import resource
import subprocess
import tempfile


def digest(data):
    return hashlib.sha256(data).hexdigest()


def region(point):
    r, c = point
    if r < 16 and c > 16:
        return 0
    if r > 16 and c < 16:
        return 1
    return -1


def footprint(tile):
    r, c, a, b = tile
    return {(r + i, c + j) for i, j in itertools.product(range(3), repeat=2)
            if i == 2 * a or j == 2 * b}


FIXED = {(2, 3), (3, 0), (30, 29), (29, 32)}


def inspect_masks(raw):
    expected = "2c51d0e8e1e1ccf37f7f2bbb55428671bbbb6518d001606cba26e68a20a4c662"
    if digest(raw) != expected:
        raise ValueError("unexpected W10 local-hole-cuts.json digest")
    masks = json.loads(raw)
    half = lambda p: (32 - p[0], 32 - p[1])
    board = itertools.product(range(33), repeat=2)
    assert {half(p) for p in FIXED} == FIXED
    assert all(region(half(p)) == {-1: -1, 0: 1, 1: 0}[region(p)] for p in board)
    for t in itertools.product(range(31), range(31), range(2), range(2)):
        r, c, a, b = t
        assert footprint((30-r, 30-c, 1-a, 1-b)) == {half(p) for p in footprint(t)}
    cuts = {frozenset((32-r if fr else r, 32-c if fc else c) for r, c in m)
            for m in masks for fr, fc in itertools.product((False, True), repeat=2)}
    assert len(cuts) == 132 and {frozenset(map(half, x)) for x in cuts} == cuts
    records = [str(len(masks))]
    for mask in masks:
        records.append(" ".join(map(str, [len(mask)] + [33*r+c for r, c in mask])))
    return ("\n".join(records) + "\n").encode()


def check_frontier(result):
    occupied = set(FIXED)
    counts = [0, 0]
    for i in result["frontier_extra_holes"]:
        p = divmod(i, 33)
        g = region(p)
        assert 0 <= i < 1089 and g >= 0 and p not in occupied
        counts[g] += 1
        occupied.add(p)
    assert max(counts) <= 5
    tiles = result["frontier_tile_ids"]
    for tid in tiles:
        assert 1 <= tid <= 3844
        k = tid-1
        points = footprint((k//124, k//4%31, k//2%2, k%2))
        assert len(points) == 5 and points.isdisjoint(occupied)
        occupied |= points
    if result["result"] == "SAT":
        assert len(occupied) == 1089
    return {"tiles": len(tiles), "holes_ne_sw": counts, "unresolved_cells": 1089-len(occupied)}


def limit_memory():
    cap = 512 * 1024**2
    resource.setrlimit(resource.RLIMIT_AS, (cap, cap))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("w10_masks", type=Path)
    parser.add_argument("--states", type=int, default=50_000_000)
    parser.add_argument("--seconds", type=int, default=120)
    parser.add_argument("--certificate", type=Path)
    args = parser.parse_args()
    source = Path(__file__).with_name("p00_dfs_memo.cpp")
    rows = inspect_masks(args.w10_masks.read_bytes())
    with tempfile.TemporaryDirectory() as build:
        exe = Path(build) / "p00_dfs_memo"
        subprocess.run(["g++", "-O3", "-std=c++17", str(source), "-o", str(exe)], check=True)
        run = subprocess.run([str(exe), str(args.states), str(args.seconds)], input=rows,
                             capture_output=True, check=True, timeout=args.seconds+25,
                             preexec_fn=limit_memory)
    result = json.loads(run.stderr)
    result["frontier_readback"] = check_frontier(result)
    result["source_sha256"] = digest(source.read_bytes())
    result["input_mask_rows_sha256"] = digest(rows)
    result["process_address_space_limit_bytes"] = 512 * 1024**2
    result["max_child_rss_kib"] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    assert result["states"] == sum(result[k] for k in (
        "branch_states", "forced_states", "dead_no_cell_option", "dead_area", "dead_component",
        "dead_no_possible_cut_hole", "dead_lower_bound", "memo_hits")) + int(result["result"] == "SAT")
    if result["result"] == "EXHAUSTED_UNSAT":
        assert run.stdout
        result["trace_sha256"] = digest(run.stdout)
        result["trace_bytes"] = len(run.stdout)
        if args.certificate:
            args.certificate.write_bytes(run.stdout)
    else:
        assert not run.stdout
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
