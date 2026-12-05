#!/usr/bin/env python3
"""Record the stock checker's cgroup counters and forward its exit status."""
import datetime
import os
from pathlib import Path
import subprocess
import sys


def snapshot(stream, phase):
    print("snapshot", phase, datetime.datetime.now(datetime.timezone.utc).isoformat(), file=stream)
    for name in ("memory.max", "memory.current", "memory.peak", "memory.events",
                 "memory.events.local", "pids.events"):
        path = Path("/sys/fs/cgroup") / name
        if path.is_file():
            print(name, path.read_text().strip(), sep="\n", file=stream)
    sample = subprocess.run(["ps", "-eo", "comm,rss", "--sort=-rss"], capture_output=True, text=True)
    print("\n".join(sample.stdout.splitlines()[:8]), file=stream, flush=True)


def main():
    path = Path(os.environ.get("W245_METRICS_DIR", "/out")) / "resources.txt"
    with path.open("w") as stream:
        snapshot(stream, "start")
        child = subprocess.Popen(sys.argv[1:])
        while True:
            try:
                code = child.wait(timeout=10)
                break
            except subprocess.TimeoutExpired:
                snapshot(stream, "sample")
        snapshot(stream, "finish")
        print("checker_process_exit", code, file=stream)
    return code if code >= 0 else 128 - code


if __name__ == "__main__":
    raise SystemExit(main())
