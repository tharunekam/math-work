"""Run a bounded search and publish independently checked, increasing dyadic certificates."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import time

search = Path(__file__).resolve().parent
checkpoints = Path("checkpoints").resolve()
relative = Path(os.environ["SEARCH"]) / "certificates"
dest = checkpoints / relative
intermediate = relative.parent / "intermediate"
branch = os.environ["BRANCH"]
out = Path(os.environ["RUNNER_TEMP"]) / "current-certificate.json"
plan = json.loads((search / "experiment.json").read_text())


def command(argv, **kw):
    return subprocess.run(argv, check=True, **kw)


def git(*args):
    command(["git", "-C", str(checkpoints), *args])


def check(path):
    command([sys.executable, str(search / "search.py"), "--verify", str(path)])
    cert = json.loads(path.read_text())
    # Recompute each ordered count as a sum of membership indicators, including the diagonal.
    points = set(cert["elements"])
    for n in range(64, cert["horizon"]):
        k = (n + 1).bit_length() - 1
        reps = sum(n - a in points for a in points)
        delta = abs(reps - 2 * k)
        from math import isqrt
        if delta > 2 * (1 + isqrt(k - 1)):
            raise ValueError((n, reps, delta))
    return cert


def publish(payload):
    h = payload["horizon"]
    directory = relative if h & (h - 1) == 0 else intermediate
    name = directory / f"horizon-{h}.json"
    blob = json.dumps(payload, separators=(",", ":")) + "\n"
    for attempt in range(4):
        git("fetch", "--quiet", "origin", branch)
        git("reset", "--hard", "FETCH_HEAD")
        path = checkpoints / name
        if path.exists():
            check(path)
            return
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(blob)
        check(path)
        git("add", "--", str(name))
        git("commit", "-m", f"Erdos66: verify every row 64..{h-1}; root 1 sorry")
        try:
            git("push", "origin", f"HEAD:refs/heads/{branch}")
            print(f"Published horizon {h} sha256 {hashlib.sha256(blob.encode()).hexdigest()}", flush=True)
            return
        except subprocess.CalledProcessError:
            if attempt == 3:
                raise
            time.sleep(2**attempt)


def latest():
    paths = list(dest.glob("horizon-*.json")) + list((checkpoints / intermediate).glob("horizon-*.json"))
    return max(paths, key=lambda p: int(p.stem.split("-")[-1]))


seed_file = latest()
best = check(seed_file)["horizon"]
last_saved = time.monotonic()
stop = last_saved + plan["wall_seconds"]
for index, seconds_per_attempt in enumerate(plan["attempt_seconds"]):
    remaining = stop - time.monotonic()
    if remaining <= 0 or best >= plan["max_horizon"]:
        break
    duration = min(plan["slice_seconds"], remaining)
    argv = [sys.executable, "-u", str(search / "frontier.py"), "--resume", str(seed_file),
            "--output", str(out), "--seed", str(plan["seed"] + index),
            "--seconds", str(duration), "--attempt-seconds", str(seconds_per_attempt),
            "--max-horizon", str(plan["max_horizon"])]
    print(" ".join(argv), flush=True)
    with subprocess.Popen(argv, stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            print(line, end="", flush=True)
            if not re.match(r"Verified every row ", line):
                continue
            data = json.loads(out.read_text())
            h = data["horizon"]
            if h <= best:
                continue
            next_power = 1 << best.bit_length()
            if h >= next_power:
                cert = {**data, "horizon": next_power,
                        "elements": [v for v in data["elements"] if v < next_power]}
                publish(cert)
                best = next_power
                last_saved = time.monotonic()
            if h > best and (h - best >= 384 or time.monotonic() - last_saved >= 900):
                publish(data)
                best = h
                last_saved = time.monotonic()
        if proc.wait():
            raise RuntimeError(f"search exited {proc.returncode}")
    if out.exists():
        data = json.loads(out.read_text())
        if data["horizon"] > best:
            publish(data)
            best = data["horizon"]
            last_saved = time.monotonic()
    seed_file = latest()
    best = max(best, check(seed_file)["horizon"])
print(f"Completed bounded search; maximum certified horizon {best}", flush=True)
