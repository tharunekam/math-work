"""Replay the exact first-pair delay table from the stored Lean source."""
from hashlib import sha256
from pathlib import Path
import json
import re
import sys

def check(source):
    match = re.search(r"private def table : Nat := (\d+)", source)
    assert match, "Missing packed delay table"
    table = int(match.group(1))
    comparisons = 0
    delays = [(table >> (4 * word)) % 16 for word in range(128)]
    assert all(0 <= value <= 9 for value in delays)
    assert [word for word, value in enumerate(delays) if value == 9] == [19, 37, 51, 69, 83, 101, 115]
    for initial in range(2048):
        delay = delays[initial % 128]
        for driver in (511, 1023):
            row = initial
            for time in range(10):
                formed = row % 4 == 2
                assert formed == (delay <= time), (initial, driver, time)
                comparisons += 1
                bit = (driver >> time) & 1
                row = (2 * row + bit) ^ (row | (row // 2))
    return {"source_sha256": sha256(source.encode()).hexdigest(),
            "entries": 128, "initial_words": 2048,
            "driver_words": [511, 1023], "time_points": [0, 9],
            "comparisons": comparisons, "all_passed": True,
            "kernel_verified": False, "root_proved": False}

if __name__ == "__main__":
    print(json.dumps(check(Path(sys.argv[1]).read_text()), sort_keys=True))
