"""Check that independently run inclusive intervals form one contiguous certificate."""
import csv
import hashlib
import json
from pathlib import Path
import re

def merge(base):
    previous = 4_000_000
    totals = dict(rows=0, bands=0, candidates=0)
    receipts = []
    for folder in sorted((p for p in base.iterdir() if p.is_dir() and p.name.isdigit()), reverse=True):
        rec = json.loads((folder / "run.json").read_text())
        output = (folder / "stdout.txt").read_bytes()
        assert rec["returncode"] == 0 and not (folder / "stderr.txt").read_bytes()
        lines = output.decode().splitlines()
        assert lines[0] == "upper,lower,bands,crt_candidates"
        rows = list(csv.reader(lines[1:-1]))
        summary = re.fullmatch(r"certified rows=(\d+) bands=(\d+) candidates=(\d+)", lines[-1])
        assert summary and rec["upper"] == previous - 1
        bands = candidates = 0
        for row in rows:
            upper, lower, number, checks = map(int, row)
            assert upper == previous - 1 and lower == max(rec["lower"], upper - upper // 1800)
            assert number == 10 and checks >= 0
            previous = lower
            bands += number
            candidates += checks
        assert previous == rec["lower"] and (len(rows), bands, candidates) == tuple(map(int,summary.groups()))
        rec.update(rows=len(rows), bands=bands, candidates=candidates, stdout_sha256=hashlib.sha256(output).hexdigest())
        receipts.append(rec)
        for key in totals:
            totals[key] += rec[key]
    return dict(previous=4_000_000, lower=previous, segments=receipts, **totals)

if __name__ == "__main__":
    print(json.dumps(merge(Path(__file__).resolve().parent), indent=2))
