"""Verify the extension using just the aggregate and the five pinned search sources."""
import hashlib
import json
from collections import Counter
from datetime import datetime
from pathlib import Path


HERE = Path(__file__).resolve().parent


def hashed(data):
    return hashlib.sha256(data).hexdigest()


def main():
    doc = json.loads((HERE / "extension-complete.json").read_bytes())
    for name,digest in doc["source_sha256"].items():
        files = [HERE.parent / folder / name for folder in ("fresh-positive","pell")]
        match, = (f for f in files if f.is_file())
        assert hashed(match.read_bytes()) == digest
    assert hashed((HERE / "run_batch.py").read_bytes()) == doc["supervisor_sha256"]
    seen = []
    count = Counter()
    maximum = 0
    hits = []
    for row in doc["workers"]:
        status = row["status"]
        assert hashed((json.dumps(status,indent=2)+"\n").encode()) == row["status_sha256"]
        raw = row["stdout_utf8"].encode("utf-8")
        assert len(raw) == status["receipt_bytes"] and hashed(raw) == status["receipt_sha256"]
        result = json.loads(raw)
        assert result["source_sha256"] == doc["source_sha256"]
        assert result["r1_signs"] == [-1,1] and result["normalized_decimal_shifts_inclusive"] == [0,3]
        assert result["all_other_coefficients_unrestricted"] and not result["full_target_checked"]
        assert status["exit_code"] == 0 and status["stderr"] == ""
        assert datetime.fromisoformat(status["started_utc"]) <= datetime.fromisoformat(status["finished_utc"])
        assert status["interval"] == result["positive_magnitude_r1_inclusive"]
        lo,hi = status["interval"]
        assert status["receipt"] == f"linear-{lo:06d}-{hi:06d}.json"
        seen.extend(range(lo,hi+1))
        counts = result["counts"].copy()
        maximum = max(maximum,counts.pop("maximum_s3_high_choice",0))
        assert all(type(value) is int and value >= 0 for value in counts.values())
        count.update(counts)
        assert status["hit_count"] == len(result["hits"])
        hits.extend({"source_interval":[lo,hi],"candidate":item} for item in result["hits"])
    assert sorted(seen) == list(range(6001,100001))
    assert doc["completed_workers"] == len(doc["workers"]) == 96
    assert doc["eligible_signed_coefficients"] == 2*sum(m%20==0 for m in seen) == 9400
    assert doc["counts"] == dict(count,maximum_s3_high_choice=maximum)
    assert doc["hits"] == hits == [] and doc["all_requested_intervals_complete"]
    assert doc["completed_intervals"] == [[6001,100000]]
    print(json.dumps({"verified_workers":len(doc["workers"]),"counts":doc["counts"],"hits":hits}))


if __name__ == "__main__":
    main()
