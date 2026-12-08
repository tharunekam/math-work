"""Audit row continuity and the size of the exact integer band in every row."""
import csv
import hashlib
import json
import sys
from pathlib import Path

def check(folder):
    run = json.loads((folder/"run.json").read_text())
    _, top, bottom, width, maximum = run["command"]
    high, low = int(top), int(bottom)
    assert run["exit"] == 0 and (folder/"stderr.txt").read_bytes() == b""
    table = folder/"stdout.csv"
    with table.open() as stream:
        rows = list(csv.DictReader(stream))
    totals = [0, 0, 0]
    expected = high
    for row in rows:
        upper, lower, ratio, bands, *counts = map(int, row.values())
        assert upper == expected and low <= lower <= upper
        assert ratio == (200 if lower >= 1049418 else 100) and bands == 10
        assert min(counts) >= 0 and sum(counts) == 511*upper//3-(ratio-1)*lower//3
        totals = [u+v for u,v in zip(totals,counts,strict=True)]
        expected = lower-1
    assert expected == low-1
    return dict(first=low,last=high,targets=high-low+1,rows=len(rows),bands=10*len(rows),
                h_by_first_two_periods=totals[0],h_by_extra_periods=totals[1],
                h_literal=totals[2],stdout_sha256=hashlib.sha256(table.read_bytes()).hexdigest(),
                command=run["command"],elapsed_seconds=run["elapsed_seconds"],exit=run["exit"])

if __name__ == "__main__":
    records = sorted([check(Path(x)) for x in sys.argv[1:]], key=lambda r:r["first"])
    assert records and all(a["last"]+1==b["first"] for a,b in zip(records,records[1:]))
    print(json.dumps(records,indent=2))
