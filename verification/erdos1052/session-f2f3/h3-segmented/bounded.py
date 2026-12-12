"""Owned fixed-budget process runner for the exact segmented H3 pilot."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import shutil
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCES = ROOT / "lemmas/H3SegmentedF2f3"
BIN = ROOT.parent / "lean-runtime/lean-4.33.1-linux/bin"
BASE = HERE.parent / "h3-residual/deps"
POLICY = {
    "claim_commit": "773ffd5a3c7a29f9e646d46fa09ec1d3c7ce6f34",
    "session_id": "sess-20261211-2242-f2f3",
    "source_commit": "61fa3e91347285df3e135ed9ecc204f34b9a0f56",
    "manifest_sha256": "bc584fd8dc3db0839f6f8ecc4d51be070a49ba76937fe02f266e5df9d8b61a04",
    "packet_index": 841,
    "mode": "sixHoles",
    "base": 10321,
    "chunk_actions": 32,
    "threads": 1,
    "lean_heap_mib": 3500,
    "rss_limit_mib": 3500,
    "command_seconds": 300,
    "experiment_seconds": 2700,
    "owned_bytes_limit": 64 * 1024 * 1024,
    "initial_free_bytes_minimum": 128 * 1024 * 1024,
    "ongoing_free_bytes_minimum": 16 * 1024 * 1024,
    "sample_seconds": 0.05,
    "automatic_escalation": False,
}


def sha(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def save(path, value):
    Path(path).write_text(json.dumps(value, indent=2) + "\n")


def owned_bytes():
    return sum(p.stat().st_size for folder in (HERE, SOURCES)
               for p in folder.rglob("*") if p.is_file())


def environment():
    env = dict(os.environ)
    env["PATH"] = str(BIN) + os.pathsep + env.get("PATH", "")
    env["LEAN_PATH"] = os.pathsep.join(map(str, (BASE, HERE, ROOT)))
    env["LEAN_NUM_THREADS"] = "1"
    return env


def experiment():
    path = HERE / "experiment.json"
    if path.exists():
        value = json.loads(path.read_text())
        if value["policy"] != POLICY:
            raise RuntimeError("frozen experiment policy changed")
        return value
    free = shutil.disk_usage(HERE).free
    size = owned_bytes()
    if free < POLICY["initial_free_bytes_minimum"]:
        raise RuntimeError("fewer than128 MiB free before experiment start")
    if size > POLICY["owned_bytes_limit"]:
        raise RuntimeError("owned files already exceed64 MiB")
    now = time.time()
    value = {"policy": POLICY, "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
             "started_epoch": now, "deadline_epoch": now + POLICY["experiment_seconds"],
             "initial_free_bytes": free, "initial_owned_bytes": size,
             "stock_verdict": None, "whole_H3_proved": False}
    save(path, value)
    return value


def run(label, argv, cwd=ROOT):
    setup = experiment()
    if not re.fullmatch(r"[A-Za-z0-9_.-]+", label):
        raise ValueError("unsafe command label")
    directory = HERE / "logs"
    directory.mkdir(exist_ok=True)
    paths = {s: directory / (label + "." + s) for s in ("stdout", "stderr")}
    record_path = directory / (label + ".json")
    if record_path.exists() or any(p.exists() for p in paths.values()):
        raise RuntimeError("refusing to overwrite existing command evidence")
    budget = min(POLICY["command_seconds"], setup["deadline_epoch"] - time.time())
    if budget <= 0:
        raise RuntimeError("fixed experiment deadline exhausted")
    record = {"label": label, "argv": argv, "cwd": str(cwd),
              "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
              "policy": POLICY, "experiment_sha256": sha(HERE / "experiment.json"),
              "timeout_seconds": budget, "exit_code": None,
              "timed_out": False, "memory_limit_hit": False, "disk_limit_hit": False,
              "peak_sampled_rss_kib": 0, "peak_owned_bytes": owned_bytes(),
              "minimum_free_bytes": shutil.disk_usage(HERE).free}
    if record["peak_owned_bytes"] > POLICY["owned_bytes_limit"] or record["minimum_free_bytes"] < POLICY["ongoing_free_bytes_minimum"]:
        raise RuntimeError("owned artifact or available disk budget unavailable")
    started = time.monotonic()
    with paths["stdout"].open("wb") as out, paths["stderr"].open("wb") as err:
        process = subprocess.Popen(argv, cwd=cwd, env=environment(), stdout=out,
                                   stderr=err, start_new_session=True)
        while process.poll() is None:
            try:
                status = Path(f"/proc/{process.pid}/status").read_text()
                match = re.search(r"^VmRSS:\s+(\d+) kB$", status, re.M)
                rss = int(match[1]) if match else 0
            except FileNotFoundError:
                rss = 0
            record["peak_sampled_rss_kib"] = max(record["peak_sampled_rss_kib"], rss)
            record["peak_owned_bytes"] = max(record["peak_owned_bytes"], owned_bytes())
            record["minimum_free_bytes"] = min(record["minimum_free_bytes"], shutil.disk_usage(HERE).free)
            record["timed_out"] = time.monotonic() - started > budget
            record["memory_limit_hit"] = rss > POLICY["rss_limit_mib"] * 1024
            record["disk_limit_hit"] = (record["peak_owned_bytes"] > POLICY["owned_bytes_limit"]
                                         or record["minimum_free_bytes"] < POLICY["ongoing_free_bytes_minimum"])
            if any(record[k] for k in ("timed_out", "memory_limit_hit", "disk_limit_hit")):
                os.killpg(process.pid, signal.SIGTERM)
                try:
                    process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
                break
            time.sleep(POLICY["sample_seconds"])
        record["exit_code"] = process.returncode
    record["seconds"] = round(time.monotonic() - started, 6)
    record["timed_out"] = record["timed_out"] or record["seconds"] > budget
    record["peak_owned_bytes"] = max(record["peak_owned_bytes"], owned_bytes())
    record["minimum_free_bytes"] = min(record["minimum_free_bytes"], shutil.disk_usage(HERE).free)
    record["disk_limit_hit"] = (record["disk_limit_hit"]
                                 or record["peak_owned_bytes"] > POLICY["owned_bytes_limit"]
                                 or record["minimum_free_bytes"] < POLICY["ongoing_free_bytes_minimum"])
    record["finished_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    for name, path in paths.items():
        record[name] = {"path": str(path.relative_to(HERE)), "bytes": path.stat().st_size, "sha256": sha(path)}
    save(record_path, record)
    print(json.dumps({"label": label, "exit_code": record["exit_code"], "seconds": record["seconds"],
                      "peak_rss_kib": record["peak_sampled_rss_kib"],
                      "stdout_bytes": record["stdout"]["bytes"], "stderr_bytes": record["stderr"]["bytes"]}), flush=True)
    return record
