"""Wait for the specific original mathematical proof intervals to finish."""
import json
import os
from pathlib import Path
import re
import subprocess
import time

run=47539933452
expected="94590ed649c6422c851c0c0df73d239cf5d10e14"
repo=os.environ["GITHUB_REPOSITORY"]


def api(path):
    return json.loads(subprocess.check_output(["gh","api",f"repos/{repo}/{path}"]))


while True:
    meta=api(f"actions/runs/{run}")
    assert meta["head_sha"]==expected and meta["event"]=="push"
    jobs=api(f"actions/runs/{run}/jobs?per_page=100")["jobs"]
    pieces={}
    for job in jobs:
        match=re.fullmatch(r"intervals \((\d+)\)",job["name"])
        if match:
            i=int(match[1])
            assert i not in pieces
            pieces[i]=job
    if any(j["status"]=="completed" and j["conclusion"]!="success" for j in pieces.values()):
        raise RuntimeError("an original proof interval failed; inspect its unmodified diagnostics")
    success=sum(j["conclusion"]=="success" for j in pieces.values())
    print(f"{success}/28 original interval jobs have passed",flush=True)
    if set(pieces)==set(range(28)) and success==28:
        for name in ("prepare","preflight"):
            assert next(j for j in jobs if j["name"]==name)["conclusion"]=="success"
        for i in range(8):
            assert next(j for j in jobs if j["name"]==f"vectors ({i})")["conclusion"]=="success"
        record=dict(run=run,source=expected,jobs=[dict(id=j["id"],name=j["name"],conclusion=j["conclusion"]) for j in jobs])
        Path("collection/original-intervals.json").write_text(json.dumps(record,indent=2)+"\n")
        break
    time.sleep(60)
