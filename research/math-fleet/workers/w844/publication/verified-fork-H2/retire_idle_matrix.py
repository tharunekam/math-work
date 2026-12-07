"""Retire only the idle duplicate of the seven-file W844 matrix."""
import json
import os
from pathlib import Path
import subprocess

repository = os.environ["GITHUB_REPOSITORY"]
duplicate = 47724906262
original = 47711603354
branch = "research/math-fleet/w844"
workflow = ".github/workflows/w844-bounded-middle.yml"
head = "5f16e5b3404addab2684d0e03b0175d3d09a8d5c"


def get(suffix):
    return json.loads(subprocess.check_output(["gh", "api", "repos/" + repository + suffix]))


def idle(record):
    return record["status"] in {"queued","pending","requested","waiting"}


evidence = {"duplicate": duplicate, "original": original, "cancel_requested": False}
try:
    old = get("/actions/runs/" + str(duplicate))
    keep = get("/actions/runs/" + str(original))
    assert repository == "tharunekam/math-work" and old["id"] == duplicate
    assert old["head_branch"] == keep["head_branch"] == branch
    assert old["path"] == keep["path"] == workflow and old["head_sha"] == head
    evidence["observed"] = {str(r["id"]): [r["head_sha"], r["status"]] for r in (old,keep)}
    if idle(old) and keep["conclusion"] != "cancelled":
        jobs = get("/actions/runs/"+str(duplicate)+"/jobs?per_page=30")["jobs"]
        retained = get("/actions/runs/"+str(original)+"/jobs?per_page=30")["jobs"]
        assert len(jobs) == len(retained) == 7
        assert sorted(j["name"] for j in jobs) == sorted(j["name"] for j in retained)
        if all(idle(j) and not j.get("runner_name") for j in jobs):
            final = get("/actions/runs/" + str(duplicate))
            if idle(final) and final["head_sha"] == head:
                subprocess.run(["gh","api","--method","POST",
                                "repos/"+repository+"/actions/runs/"+str(duplicate)+"/cancel"],check=True)
                evidence["cancel_requested"] = True
except (AssertionError,subprocess.CalledProcessError,KeyError) as exc:
    evidence["guard_diagnostic"] = type(exc).__name__ + ": " + str(exc)
dest=Path(os.environ["GITHUB_WORKSPACE"])/"results"
dest.mkdir(exist_ok=True)
(dest/"owned-matrix-retirement.json").write_text(json.dumps(evidence,indent=2)+"\n")
print(json.dumps(evidence),flush=True)
