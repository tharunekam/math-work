"""Replay the H1 rank-13 finite search against the pinned short-capacity table."""

import hashlib
import json
import math
import re
import subprocess
import tempfile
from itertools import combinations
from pathlib import Path


def digest(data):
    return hashlib.sha256(data).hexdigest()


def four_free(word, width):
    return all(
        not (word & (word >> d) & (word >> (2 * d)) & (word >> (3 * d)))
        for d in range(1, (width - 1) // 3 + 1)
    )


def exercise(binary, rank):
    raw = subprocess.check_output([str(binary), str(rank)], cwd=binary.parent)
    return raw, [tuple(map(int, line.split())) for line in raw.splitlines()]


def replay():
    here = Path(__file__).resolve().parent
    source, = here.parent.parent.glob("Erdos142*.lean")
    page_line, = (line for line in source.read_text().splitlines()
                  if line.startswith("private def page (i"))
    pages = [int(x, 16) for x in re.findall(r"0x([0-9a-fA-F]+)", page_line)]
    assert len(pages) == 32
    cap = bytes((pages[n // 128] >> (12 * (n % 128))) % 16 for n in range(4096))
    assert digest(cap) == "b3c0ddf1cc8a35fbc32ecef13a9f91d365fde3b0910be4dcb3f533c864da9ce1"

    with tempfile.TemporaryDirectory() as temporary:
        scratch = Path(temporary)
        binary = scratch / "replay"
        (scratch / "short-cap12.bin").write_bytes(cap)
        subprocess.run(["c++", "-std=c++20", "-O3", str(here / "replay.cpp"),
                        "-o", str(binary)], check=True)
        raw14, controls = exercise(binary, 14)
        raw13, rows = exercise(binary, 13)
        _, exceptions = exercise(binary, -1)

    assert digest(raw14) == "11f6519e4284c1ab152cf2658a7387364a1821f88c58baf3a44077af72ec5c78"
    assert len(controls) == 12 and all(ok for _, ok, _ in controls)
    assert digest(raw13) == "91bcbd044032debc428663669ac6f03b5d6c8c8663e2d51ab497c3fe1cb699e9"
    assert len(rows) == 1186 and sum(ok for _, ok, _ in rows) == 1185
    assert [(w, n) for w, ok, n in rows if not ok] == [(2999143, 9222)]
    assert sum(n for _, _, n in rows) == 4165389

    suffix = 2999143 << 22
    right = 32588937006468
    assert right.bit_count() == 20 and four_free(suffix | (right << 45), 90)
    assert exceptions[0] == (-1, 0, 9222, right)
    passed = {i for i, ok, _, _ in exceptions if i >= 0 and ok}
    failed = sorted(set(range(22)) - passed)
    assert failed == [6, 9, 11, 21]
    # Each rank-13 board has eight front sites, so it contains a passing singleton.
    assert len(failed) < 21 - 13
    four_sites = (0, 1, 2, 8)
    selected = sum(1 << b for b in four_sites)
    assert set(four_sites) <= passed
    physical = []
    for indices in combinations(range(22), 8):
        front = sum(1 << b for b in indices)
        if four_free(suffix | front, 45):
            physical.append(front)
    assert len(physical) == 186 and all(front & selected for front in physical)

    print(json.dumps({
        "kind": "native finite replay",
        "rank": 13,
        "suffixes": len(rows),
        "suffix_only_passed": sum(ok for _, ok, _ in rows),
        "calls": sum(n for _, _, n in rows),
        "rank13_rows_sha256": digest(raw13),
        "exception": 2999143,
        "right20_witness": right,
        "exception_failed_singletons": failed,
        "required_front_sites": 8,
        "front_subsets_examined": math.comb(22, 8),
        "physical_exception_fronts": len(physical),
        "passing_singletons_hitting_every_physical_front": four_sites,
    }, indent=2))


if __name__ == "__main__":
    replay()
