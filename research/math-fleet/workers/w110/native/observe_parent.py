"""Watch the exact H1 producer, authenticate both closed theorems, then create one parent request."""
import argparse
import base64
import hashlib
import importlib.util
import json
import lzma
import os
from pathlib import Path
import subprocess
import tempfile
import time
import zipfile

import verify_parent as parent

REPO = "repos/tharunekam/math-work"
BRANCH = "research/math-fleet/w110"
REQUEST = "research/math-fleet/workers/w110/native/parent/request.json"
HEAVY_ID = 15932000080
HEAVY_DIGEST = "sha256:9af92daadf0ebcb348643c81415230921d60161c13f96c9105c25e3f5395772b"
LIGHT_JOB = "Compile the fully instantiated pentagon-light H1 theorem"
REGIONAL = {
    "0": (parent.LIGHT_RUN, "40f04251c39dbb46dd39094dd7149817dbe5c2533c3c5381b82d919db3cb8df1"),
    "4": (47504628742, "620625a2bcace1ecfb9f549e3f7a403c4697c79e9162db63e4277c3eb45847de"),
    "8": (47499932264, "4717b1a5eb7964e0094b8f28a51dfdd6a8ee05d968f4d7030620173cf25625fe"),
}
HERE = Path(__file__).resolve().parent

def api(path, body=None):
    cmd = ["gh", "api", REPO + path]
    if body is not None:
        cmd += ["--method", "PUT", "--input", "-"]
    raw = subprocess.check_output(cmd, input=None if body is None else json.dumps(body).encode())
    return json.loads(raw)

def paged(path, key):
    rows = []
    for page in range(1, 101):
        data = api(path + f"?per_page=100&page={page}")[key]
        rows.extend(data)
        if len(data) < 100:
            return rows
    raise ValueError("unexpected pagination for " + path)

def report(**data):
    print(json.dumps(data, sort_keys=True), flush=True)
    p = Path(os.getenv("OBSERVER_RECEIPT", "observer-receipt.json"))
    p.write_text(json.dumps(data, indent=2) + "\n")

def output(**values):
    if path := os.getenv("GITHUB_OUTPUT"):
        with open(path, "a") as stream:
            for key, value in values.items():
                print(f"{key}={value}", file=stream)

def inspect():
    run = api(f"/actions/runs/{parent.LIGHT_RUN}")
    parent.need(run["id"] == parent.LIGHT_RUN and run["head_sha"] == parent.LIGHT_HEAD and
                run["head_branch"] == "research/math-fleet/w113" and
                run["path"] == ".github/workflows/w113-registered-native-recovery.yml", "different light producer")
    attempt = run["run_attempt"]
    path = f"/actions/runs/{parent.LIGHT_RUN}/attempts/{attempt}/jobs"
    jobs = paged(path, "jobs")
    matching = [j for j in jobs if j["name"].split(" / ")[-1] == LIGHT_JOB]
    parent.need(len(matching) <= 1, "ambiguous integrated job")
    if matching and matching[0]["status"] == "completed":
        job = matching[0]
        parent.need(job["conclusion"] == "success", f"integrated job {job['id']}: {job['conclusion']}")
        name = "w113-h1-integrated-" + parent.LIGHT_HEAD
        arts = [a for a in paged(f"/actions/runs/{parent.LIGHT_RUN}/artifacts", "artifacts") if a["name"] == name and not a["expired"]]
        parent.need(len(arts) == 1, "genuine successful job missing unique original H1 archive")
        return {"state":"ready", "run":run["id"], "attempt":attempt, "job":job["id"], "archive":arts[0]}
    parent.need(run["status"] != "completed", f"terminal H1 producer without a positive integrated job: {run['conclusion']}")
    return {"state":"waiting", "run":run["id"], "attempt":attempt, "status":run["status"], "visible_jobs":len(jobs)}

def verify_light_sources(verdict, evidence, pinned):
    parent.verify_light(pinned, verdict)
    for name in parent.MODULES:
        if name in pinned.REGION_MODULES:
            source = lzma.decompress(base64.b64decode((evidence/"bridge"/(name + ".lean.xz.b64")).read_bytes()))
        elif name == "H1Complete":
            source = (evidence/"release/final/H1Complete.lean").read_bytes()
        else:
            source = (evidence/"release/physical/tools/assembly"/(name + ".lean")).read_bytes()
        parent.need(hashlib.sha256(source).hexdigest() == verdict["modules"][name]["source_sha256"], "different upper source " + name)
    for label, (rid, digest) in REGIONAL.items():
        region = verdict["regions"][label]
        parent.need(region["run"] == rid and region["proof_source_sha256"] == digest and
                    f"H1Cell{int(label):02}.olean" in region["verified_files"], "different regional proof " + label)

def authenticate(ready, evidence, native, temp):
    helper = evidence / "release/final/integrated.py"
    parent.need(parent.sha(helper) == "125a4ff753a89f49087c1fa50262edbce35f639986269f57b659abc3b5f904fc", "wrong verifier")
    spec = importlib.util.spec_from_file_location("accepted_h1", helper)
    pinned = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(pinned)
    light = ready["archive"]
    heavy = api(f"/actions/artifacts/{HEAVY_ID}")
    parent.need(heavy["digest"] == HEAVY_DIGEST and heavy["workflow_run"]["head_sha"] == parent.HEAVY_HEAD and
                heavy["workflow_run"]["id"] == parent.HEAVY_RUN and not heavy["expired"], "heavy archive provenance")
    parent.need(light["workflow_run"]["id"] == parent.LIGHT_RUN and light["workflow_run"]["head_sha"] == parent.LIGHT_HEAD,
                "light archive provenance")
    request = {"heavy":{"artifact_id":HEAVY_ID, "zip_sha256":HEAVY_DIGEST},
               "light":{"artifact_id":light["id"], "zip_sha256":light["digest"]}}
    parent.OUT = temp
    lp = parent.get_original(pinned, request, "light", parent.LIGHT_RUN, parent.LIGHT_HEAD, light["name"])
    with zipfile.ZipFile(lp) as z:
        parent.need(z.testzip() is None, "damaged original light ZIP")
        verify_light_sources(json.loads(z.read(parent.member(z, "full-H1-verdict.json"))), evidence, pinned)
    hp = parent.get_original(pinned, request, "heavy", parent.HEAVY_RUN, parent.HEAVY_HEAD, "w110-heavy-closed-and-parent-" + parent.HEAVY_HEAD)
    bindings = native / "source-bindings.json"
    parent.need(parent.sha(bindings) == "3287fb423ab5b431e977086dea5779a9bd290da1ae5215a8b1412733a8f8521d", "different heavy sources")
    with zipfile.ZipFile(hp) as z:
        parent.need(z.testzip() is None, "damaged original heavy ZIP")
        objects = parent.heavy_objects(z, parent.read(bindings), temp/"restored", temp)
    parent.need(objects["archive_sha256"] == "a3969801402035b9c056d531a0d45f6c35b1405412b99d2113836e18b2d0f65b", "different original object archive")
    return request

def existing():
    # A listing of the tree of a pinned branch commit distinguishes a missing request from network/permission errors.
    head = api("/git/ref/heads/" + BRANCH)["object"]["sha"]
    tree = api("/git/trees/" + head + "?recursive=1")
    parent.need(not tree["truncated"], "incomplete request census")
    row = next((x for x in tree["tree"] if x["path"] == REQUEST), None)
    if row is None:
        return head, None
    return head, json.loads(base64.b64decode(api("/git/blobs/" + row["sha"])["content"]))

def issue(request):
    run = int(os.environ["GITHUB_RUN_ID"])
    payload = {**request, "observer_run":run, "proof_commit":parent.PROOF}
    head, old = existing()
    if old is None:
        data = (json.dumps(payload, sort_keys=True, indent=2) + "\n").encode()
        try:
            result = api("/contents/" + REQUEST, {"branch":BRANCH, "message":"Request native parent verification of both accepted Vega13 halves",
                                                  "content":base64.b64encode(data).decode()})
            return result["commit"]["sha"], True
        except subprocess.CalledProcessError:
            head, old = existing()
            if old is None:
                raise
    parent.need(all(old.get(k) == v for k, v in request.items()), "another parent request occupies the canonical path")
    # A prior push by another owner has its own checker. A retry of this same observer can resume its reusable job.
    return head, old.get("observer_run") == run

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("operation", choices=("wait","issue"))
    p.add_argument("--seconds", type=int, default=7200)
    p.add_argument("--evidence", type=Path)
    args = p.parse_args()
    if args.operation == "wait":
        deadline = time.monotonic() + args.seconds
        while True:
            try:
                result = inspect()
            except subprocess.CalledProcessError as err:
                if time.monotonic() >= deadline:
                    raise
                report(state="retry", error=str(err), run=parent.LIGHT_RUN)
            else:
                report(**result)
                if result["state"] == "ready" or time.monotonic() >= deadline:
                    output(state=result["state"])
                    return
            time.sleep(min(150, max(1, deadline-time.monotonic())))
    ready = inspect()
    parent.need(ready["state"] == "ready", "no successful H1 job")
    with tempfile.TemporaryDirectory() as directory:
        request = authenticate(ready, args.evidence, HERE, Path(directory))
    head, start = issue(request)
    report(state="issued" if start else "already_requested", request=request, head=head, light_job=ready["job"])
    output(start=str(start).lower(), request_commit=head)

if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, subprocess.SubprocessError) as exc:
        report(state="blocked", run=parent.LIGHT_RUN, reason=str(exc), recovery="Inspect the producer and rerun the observer after the same pinned run is repaired.")
        raise
