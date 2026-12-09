"""Verify per-process receipts and report only completed non-overlapping intervals."""
import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path

from run_batch import EXPECTED, HERE, check_sources


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def summary(require_complete):
    check_sources()
    rows = []
    covered = set()
    hits = []
    counts = Counter()
    highest = 0
    for status_file in sorted(HERE.glob("status-*.json")):
        status_bytes = status_file.read_bytes()
        status = json.loads(status_bytes)
        if status["exit_code"] != 0 or status["stderr"]:
            raise RuntimeError(f"unsuccessful worker: {status_file.name}")
        lo, hi = status["interval"]
        assert 6001 <= lo <= hi <= 100000
        assert status_file.name == f"status-{lo:06d}-{hi:06d}.json"
        receipt_name = f"linear-{lo:06d}-{hi:06d}.json"
        assert status["receipt"] == receipt_name
        exact = (HERE / receipt_name).read_bytes()
        assert sha256(exact) == status["receipt_sha256"] and len(exact) == status["receipt_bytes"]
        data = json.loads(exact)
        assert data["source_sha256"] == EXPECTED and data["positive_magnitude_r1_inclusive"] == [lo,hi]
        assert data["r1_signs"] == [-1,1] and data["normalized_decimal_shifts_inclusive"] == [0,3]
        assert data["all_other_coefficients_unrestricted"] and not data["full_target_checked"]
        assert status["hit_count"] == len(data["hits"])
        if not covered.isdisjoint(range(lo,hi+1)):
            raise RuntimeError(f"overlapping receipt: {receipt_name}")
        covered.update(range(lo,hi+1))
        for hit in data["hits"]:
            hits.append({"source_interval":[lo,hi],"candidate":hit})
        count = data["counts"]
        highest = max(highest,count.get("maximum_s3_high_choice",0))
        counts.update({k:v for k,v in count.items() if k != "maximum_s3_high_choice"})
        rows.append(dict(status=status,status_sha256=sha256(status_bytes),
                         stdout_utf8=exact.decode("utf-8")))
    intervals = []
    for k in sorted(covered):
        if intervals and intervals[-1][1] == k-1:
            intervals[-1][1] = k
        else:
            intervals.append([k,k])
    complete = intervals == [[6001,100000]]
    if require_complete and not complete:
        raise RuntimeError("requested interval is still incomplete")
    return dict(shape="strict denominator-three quartic-input plateau with cubic triangular output index",
                requested_primitive_r1_magnitudes=[6001,100000],completed_intervals=intervals,
                all_requested_intervals_complete=complete,completed_workers=len(rows),
                eligible_signed_coefficients=2*sum(k%20 == 0 for k in covered),
                counts=dict(counts,maximum_s3_high_choice=highest),hits=hits,
                source_sha256=EXPECTED,supervisor_sha256=sha256((HERE/"run_batch.py").read_bytes()),
                workers=rows,original_problem_solved=False,lean_run=False,official_checked=False)


if __name__ == "__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("--require-complete",action="store_true")
    parser.add_argument("--brief",action="store_true")
    args=parser.parse_args()
    data=summary(args.require_complete)
    if args.brief:
        data.pop("workers")
    print(json.dumps(data,indent=2))
