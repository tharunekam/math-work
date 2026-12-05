"""Verify the original Actions archive and stage content-addressed Git blobs."""
import base64
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import zipfile

repo = os.environ["GITHUB_REPOSITORY"]
assert repo == "tharunekam/math-work"
path = Path(os.environ["PACKET"])
request = json.loads((path / "archive-request.json").read_text())

def api(endpoint, data=None):
    args = ["gh", "api", "repos/" + repo + "/" + endpoint]
    if data is not None:
        args += ["--method", "POST", "--input", "-"]
    return subprocess.check_output(args, input=json.dumps(data).encode() if data is not None else None)

def blob(data):
    sha = json.loads(api("git/blobs", {"encoding": "base64",
        "content": base64.b64encode(data).decode()}))["sha"]
    assert sha == hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    return sha

def digest(data):
    return hashlib.sha256(data).hexdigest()

for item in request["runs"]:
    run_id = int(item["id"])
    run = json.loads(api("actions/runs/" + str(run_id)))
    assert run["head_branch"] == "research/math-fleet/w41"
    assert run["path"] == ".github/workflows/w41-erdos159-helpers.yml"
    assert run["status"] == "completed" and run["head_sha"] == item["commit"]
    artifacts = json.loads(api(f"actions/runs/{run_id}/artifacts"))["artifacts"]
    expected_name = f"w41-erdos159-helpers-{run_id}-{run['run_attempt']}"
    art, = (a for a in artifacts if a["name"] == expected_name and not a["expired"])
    raw = api(f"actions/artifacts/{art['id']}/zip")
    assert len(raw) == art["size_in_bytes"] and "sha256:" + digest(raw) == art["digest"]
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        data = {n: archive.read(n) for n in archive.namelist() if not n.endswith("/")}
    hashes = {}
    for line in data["SHA256SUMS"].decode().splitlines():
        h, name = line.split("  ", 1)
        assert name not in hashes and digest(data[name]) == h
        hashes[name] = h
    assert set(hashes) == set(data) - {"SHA256SUMS"}
    r = json.loads(data["receipt.json"])
    spec = json.loads(data["helper-check.json"])
    assert r["github_sha"] == r["evidence_commit"] == run["head_sha"]
    assert r["formal_commit"] == spec["formal_commit"]
    assert r["packages"]["mathlib"] == spec["mathlib_commit"]
    assert digest(data["lake-manifest.json"]) == spec["manifest_sha256"]
    assert digest(data["helper-check.json"]) == r["request_sha256"]
    assert int(r["run_id"]) == run_id and int(r["run_attempt"]) == run["run_attempt"]
    assert r["full_problem_proved"] is False and r["official_checker_run"] is False
    assert {s["file"]:s["sha256"] for s in r["sources"]} == {s["file"]:s["sha256"] for s in spec["sources"]}
    assert all(digest(data[s["file"]]) == s["sha256"] for s in r["sources"])
    cmds = r["commands"]
    for c in cmds:
        assert digest(data[c["stdout_file"]]) == c["stdout_sha256"]
        assert digest(data[c["stderr_file"]]) == c["stderr_sha256"]
    if run["conclusion"] == "success":
        assert r["result"] == "helper_compile_signature_and_axiom_checks_passed"
        assert set(r["declarations"]) == set(spec["declarations"])
        assert all(set(a["axioms"]) <= {"Classical.choice","propext","Quot.sound"} for a in r["declarations"].values())
        assert not r["compile_errors"] and not r["audit_errors"] and all(c["exit_code"] == 0 for c in cmds)
        for c in cmds:
            if c["stdout_file"].startswith(("compile-", "audit-")):
                for key in ("stdout_file", "stderr_file"):
                    assert not re.search(rb": (warning|error)(?:\([^)]*\))?:", data[c[key]])
    else:
        assert r["result"] == "failed"
    jobs = json.loads(api(f"actions/runs/{run_id}/attempts/{run['run_attempt']}/jobs"))["jobs"]
    job, = jobs
    origin = {"run_id":run_id,"run_url":run["html_url"],"job_id":job["id"],
              "source_commit":run["head_sha"],"artifact_id":art["id"],
              "zip_sha256":digest(raw),"receipt_sha256":digest(data["receipt.json"]),
              "scope":r["scope"],"full_problem_proved":False,"official_checker_run":False,
              "compiled_modules":len(spec["compile_modules"]),"audited_modules":len(spec["audit_modules"]),
              "audited_declarations":len(r.get("declarations",{})),"result":r["result"],
              "archive_entries_checked":len(hashes),"command_count":len(cmds),
              "successful_module_compilations":sum(c["exit_code"]==0 and c["stdout_file"].startswith("compile-") for c in cmds)}
    out = {name:blob(source) for name,source in [("original-artifact.zip",raw),
           ("receipt.json",data["receipt.json"]),("origin.json",(json.dumps(origin,indent=2,sort_keys=True)+"\n").encode())]}
    print("W41_ARCHIVE_RESULT " + json.dumps({"run_id":run_id,"blobs":out,"origin":origin},separators=(",",":")))

    # Preserve a verified artifact on the worker branch. A parent may advance
    # that branch while this job is running. A non-fast-forward race must leave
    # all the parent's edits intact.
    branch = "research/math-fleet/w41"
    packet = path.as_posix()
    request_path = packet + "/archive-request.json"
    request_bytes = (path / "archive-request.json").read_bytes()
    request_blob = hashlib.sha1(b"blob " + str(len(request_bytes)).encode() + b"\0" + request_bytes).hexdigest()
    archive_dir = f"{packet}/verification/attempt-{run['run_number']}"
    for retry in range(4):
        tip = json.loads(api("git/ref/heads/" + branch))["object"]["sha"]
        if json.loads(api(f"contents/{request_path}?ref={tip}"))["sha"] != request_blob:
            raise RuntimeError("A newer archive request owns the worker checkpoint.")
        expected_tree = json.loads(api("git/commits/" + tip))["tree"]["sha"]
        entries = [{"path":archive_dir+"/"+name,"type":"blob","mode":"100644","sha":sha}
                   for name,sha in out.items()]
        new_tree = json.loads(api("git/trees", {"base_tree":expected_tree, "tree":entries}))["sha"]
        if new_tree == expected_tree:
            print("Archival paths already match at", tip)
            break
        result_kind = "passed" if run["conclusion"] == "success" else "failed"
        commit = json.loads(api("git/commits", {
            "message":f"Erdős 159: preserve {result_kind} checker run {run_id} with original evidence; 1 root sorry",
            "tree":new_tree, "parents":[tip]}))["sha"]
        target = "repos/" + repo + "/git/refs/heads/" + branch
        update = subprocess.run(["gh","api","--method","PATCH",target,"--input","-"],
                                input=json.dumps({"sha":commit,"force":False}).encode(),
                                stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        if update.returncode == 0:
            print("Archived original evidence at", commit)
            break
        if json.loads(api("git/ref/heads/" + branch))["object"]["sha"] == tip:
            raise RuntimeError("The worker branch rejected the archive write.")
    else:
        raise RuntimeError("Worker branch advanced during all four fast-forward attempts.")
