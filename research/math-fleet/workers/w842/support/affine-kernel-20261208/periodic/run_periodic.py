"""Run independently reproducible, disjoint finite target intervals."""
import concurrent.futures
import json
from pathlib import Path
import subprocess
import sys
import time

base = Path(__file__).resolve().parent
boundaries = list(map(int, sys.argv[1:]))
if len(boundaries) < 2 or any(a <= b for a, b in zip(boundaries, boundaries[1:])):
    raise ValueError("descending exclusive upper endpoint and lower endpoints required")

def run(interval):
    upper, lower = interval
    folder = base / "periodic-runs" / str(lower)
    folder.mkdir(parents=True, exist_ok=True)
    command = ["periodic",str(upper-1),str(lower),"1800","1600"]
    started = time.monotonic()
    with (folder/"stdout.csv").open("wb") as out, (folder/"stderr.txt").open("wb") as err:
        result = subprocess.run([str(base/command[0]), *command[1:]], stdout=out, stderr=err)
    receipt = {"command":command,"elapsed_seconds":round(time.monotonic()-started,3),"exit":result.returncode}
    (folder/"run.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(lower,receipt,flush=True)
    return result.returncode

with concurrent.futures.ThreadPoolExecutor(max_workers=3) as executor:
    statuses = list(executor.map(run,zip(boundaries,boundaries[1:])))
sys.exit(int(any(statuses)))
