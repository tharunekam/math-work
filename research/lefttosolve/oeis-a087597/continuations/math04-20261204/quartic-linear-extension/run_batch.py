"""Run one inclusive quartic linear-coefficient interval and bind its exact stdout."""
import argparse
import hashlib
import json
import subprocess
import sys
import time
from datetime import datetime, timezone
from pathlib import Path


HERE = Path(__file__).resolve().parent
FRESH = HERE.parent / "fresh-positive"
PROGRAM = "quartic_linear_reconstruct.py"
EXPECTED = {
    PROGRAM: "2636352fed770efb4a4805aceaf2752f80af0d86fb8521560de207ec898e5112",
    "quartic-linear-construction.md": "486af4610900256f4a56e25a878ac8914d157631c23b35188c2b751e35234504",
    "inverse_cubic.py": "a919930e679fafe4ac7080a92043946160f2839c74d72e268c5dc65acbd5a8e8",
    "inverse_cubic_shifts.py": "f5fbc7888acd283919c585f4bc7e3a9ae449a1776cdb81f843818c179fc9df11",
    "inverse_output.py": "a8bc3dec4afacbd81aab963d7f8b60f4049f27733a92b2962381982dfd14ff69",
}


def now():
    return datetime.now(timezone.utc).isoformat()


def check_sources():
    for name, expected in EXPECTED.items():
        p = FRESH / name
        if not p.exists():
            p = HERE.parent / "pell" / name
        if hashlib.sha256(p.read_bytes()).hexdigest() != expected:
            raise RuntimeError(f"source hash mismatch: {name}")


def save(path, content):
    temp = path.with_suffix(".tmp")
    temp.write_bytes(content)
    temp.replace(path)


def run(first, last):
    assert 6001 <= first <= last <= 100000
    check_sources()
    receipt_file = HERE / f"linear-{first:06d}-{last:06d}.json"
    status_file = HERE / f"status-{first:06d}-{last:06d}.json"
    if receipt_file.exists() or status_file.exists():
        raise RuntimeError("interval output already exists")
    argv = [PROGRAM, str(first), str(last)]
    started = now()
    start_seconds = time.monotonic()
    p = subprocess.run([sys.executable, "-B", *argv], cwd=FRESH, capture_output=True)
    elapsed = time.monotonic()-start_seconds
    ended = now()
    status = dict(interval=[first,last],program=PROGRAM,python=sys.version.split()[0],
                  started_utc=started,finished_utc=ended,elapsed_seconds=round(elapsed,6),
                  exit_code=p.returncode,stderr=p.stderr.decode())
    if p.returncode == 0:
        check_sources()
        result = json.loads(p.stdout)
        assert result["source_sha256"] == EXPECTED
        assert result["positive_magnitude_r1_inclusive"] == [first,last]
        assert result["r1_signs"] == [-1,1] and result["normalized_decimal_shifts_inclusive"] == [0,3]
        assert result["all_other_coefficients_unrestricted"] and not result["full_target_checked"]
        status.update(receipt=receipt_file.name,receipt_bytes=len(p.stdout),
                      receipt_sha256=hashlib.sha256(p.stdout).hexdigest(),hit_count=len(result["hits"]))
        save(receipt_file,p.stdout)
    save(status_file,(json.dumps(status,indent=2)+"\n").encode())
    print(json.dumps(status),flush=True)
    if p.returncode:
        raise SystemExit(p.returncode)
    if result["hits"]:
        print(json.dumps(result["hits"]),flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser()
    parser.add_argument("first",type=int)
    parser.add_argument("last",type=int)
    args=parser.parse_args()
    run(args.first,args.last)
