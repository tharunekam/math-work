"""Replay the exact normalized-closed owner gate against published evidence, without executing Lean."""
import base64
from datetime import datetime
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ROUND = HERE.parent
ROOT = ROUND.parent
OUT = ROUND / "verification/normalized/evidence"
REVIEW = ROOT / "math_resume_round2/review/normalized_closed/REVIEW.json"
SOURCE = ROOT / "math_resume_round2/lean/combined/owner"
HASH = lambda b: hashlib.sha256(b).hexdigest()
read = lambda path: json.loads(path.read_bytes())
blob = lambda b: hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()
meta = read(HERE / "NORMALIZED_HOSTED_API.json")
fetched = read(HERE / "NORMALIZED_SOURCE_READBACKS.json")
deps = read(HERE / "NORMALIZED_DEPENDENCY_READBACKS.json")
review = read(REVIEW)
run, job, art = meta["run"], meta["job"], meta["artifact"]
commit = "0afcdae17c39aa488a2d869c0ec219174653338b"
assert run["head_sha"] == art["workflow_run"]["head_sha"] == commit
assert run["id"] == job["run_id"] == art["workflow_run"]["id"] == 46378174960
assert run["attempt"] == 1 and run["head_branch"] == "research/math-fleet/w02" and run["event"] == "push"
assert run["conclusion"] == job["conclusion"] == "success" and run["status"] == job["status"] == "completed"
assert job["id"] == 141710584494 and art["id"] == 15357322847
assert all(s["status"] == "completed" and s["conclusion"] == "success" for s in job["steps"])
zip_path = OUT.parent / "evidence.zip"
assert zip_path.stat().st_size == art["size_in_bytes"] == 31685
zip_sha = HASH(zip_path.read_bytes())
assert zip_sha == art["digest"].removeprefix("sha256:") == "60ad3818d5e6df1a2386055190ac8913297e1e66951852271a16800ff76f9782"
disk = {p.name for p in OUT.iterdir() if p.is_file()}
with ZipFile(zip_path) as z:
    assert z.testzip() is None and len(z.namelist()) == len(disk) and set(z.namelist()) == disk
    assert all(z.read(n) == (OUT / n).read_bytes() for n in disk)
manifest = {}
for line in (OUT / "SHA256SUMS").read_text().splitlines():
    sha, name = line.split("  ", 1)
    assert name not in manifest and sha == HASH((OUT / name).read_bytes())
    manifest[name] = sha
assert set(manifest) == disk - {"SHA256SUMS"}

prov, result, env = [read(OUT / f) for f in ("provenance.json","result.json","environment.json")]
assert prov["owner"] == review["repository"] == meta["repository"]
assert prov["source_commit"] == result["source_commit"] == commit
assert prov["run_id"] == result["run_id"] == str(run["id"]) and prov["run_attempt"] == result["run_attempt"] == "1"
assert fetched["reviewed_owner_files"] == review["candidate_files"]
for path, expected in review["candidate_files"].items():
    b = (SOURCE / path).read_bytes()
    assert len(b) == expected["size_bytes"] and HASH(b) == expected["sha256"] and blob(b) == expected["git_blob"]
    name = Path(path).name
    if name.endswith(".lean"):
        assert (OUT / name).read_bytes() == b
        assert prov["source_files"][name] == {"sha256":HASH(b),"git_blob":blob(b)}
    else:
        key = "driver_sha256" if name == "verify.py" else "workflow_sha256"
        assert prov[key] == HASH(b)
assert prov["parent_reduction_commit"] == "e191f84ed55c2358d609a1160837cbc1397e06bd"
assert prov["proof_dependency_commit"] == "74b5efb5646f9b8835085af94ec7289d431e16b0"
for dep, file, field in [("accepted_h1","AcceptedProof.lean","proof_dependency_blob"),
                         ("parent_reduction","ReducedParent.lean","parent_reduction_blob")]:
    b = (OUT / file).read_bytes()
    assert deps[dep] == {"bytes":len(b),"git_blob":blob(b),"sha256":HASH(b)} and prov[field] == blob(b)
assert prov["proof_dependency_sha256"] == deps["accepted_h1"]["sha256"] == review["accepted_h1_sha256"]
get = lambda name: (OUT / name).read_bytes()
assert get("AcceptedBounds.lean") == get("AcceptedProof.lean") + get("AcceptedBounds.append.lean")
assert get("GuardedHelper.lean") == get("Erdos1013NormalizedClosed.lean") + b"\n" + get("IndependentGuards.lean")
assert all(HASH(get(n)) == sha for n,sha in review["assembled_replay_sha256"].items())
assert prov["accepted_module_sha256"] == manifest["AcceptedBounds.lean"]
assert prov["guarded_sha256"] == result["guarded_sha256"] == manifest["GuardedHelper.lean"]
oldenv = read(ROUND / "verification/initial/evidence/environment.json")
assert env["packages"] == oldenv["packages"] and env["versions"] == oldenv["versions"]
assert env["packages"]["mathlib"] == review["mathlib_commit"]
assert "4.33.1" in env["versions"]["lean"] and oldenv["pins"]["lean_commit"] in env["versions"]["lean"]
workflow = (SOURCE / ".github/workflows/math-fleet-w02-normalized-closed.yml").read_text()
assert oldenv["pins"]["formal_conjectures_commit"] in workflow and env["elan_bootstrap_commit"] in workflow
host = "/home/runner/work/open-math-agents/open-math-agents/"
phases = {}
for phase, tail, exitfield in [("dependency-build",["build","FleetResearchReplay.AcceptedBounds"],"dependency_exit_code"),
                              ("kernel",["env","lean",host+"evidence/GuardedHelper.lean"],"kernel_exit_code")]:
    data = read(OUT / (phase+".json"))
    assert data["argv"] == [host+".elan/bin/lake",*tail] and data["exit_code"] == result[exitfield] == 0
    elapsed = (datetime.fromisoformat(data["finished_at"])-datetime.fromisoformat(data["started_at"])).total_seconds()
    assert 0 < elapsed < 1200
    phases[phase] = data | {"elapsed_seconds":elapsed}
assert "Build completed successfully" in get("dependency-build.log").decode()

frozen = ROOT / "math_runtime_path/tools/frozen_verifier.py"
assert HASH(frozen.read_bytes()) == review["frozen_adapter_sha256"] == deps["frozen_adapter"]["sha256"]
assert blob(frozen.read_bytes()) == deps["frozen_adapter"]["git_blob"]
driver_path = SOURCE / "research/math-fleet/workers/w02/normalized-closed/verify.py"
spec = importlib.util.spec_from_file_location("normalized_owner_driver", driver_path)
driver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)
assert driver.THEOREMS == tuple(review["declarations_reviewed"])
assert result["accepted"] is True and result["scope"] == "research_helper" and result["claims_catalog_closure"] is False
with tempfile.TemporaryDirectory(dir=HERE) as tmp:
    root = Path(tmp)
    control = root / "control"
    subprocess.run(["git","init","-q",str(control)],check=True)
    raw = base64.b64decode(fetched["frozen_commit_raw_base64"],validate=True)
    actual = subprocess.check_output(["git","-C",str(control),"hash-object","-w","-t","commit","--stdin"],input=raw).decode().strip()
    assert actual == prov["frozen_adapter_commit"] == fetched["frozen_commit"] == driver.FROZEN_VERIFIER
    subprocess.run(["git","-C",str(control),"update-ref","HEAD",actual],check=True)
    target = control / "research/math-fleet/verifier/verify.py"
    target.parent.mkdir(parents=True)
    shutil.copyfile(frozen,target)
    os.environ.update(GITHUB_SHA=commit,GITHUB_RUN_ID=str(run["id"]),GITHUB_RUN_ATTEMPT="1")
    driver.ROOT,driver.OUT = root,OUT
    driver.gate()
    logs = get("kernel.log").decode()
    actual_reports = driver.checked_reports(driver.trusted_adapter(),logs)
assert len(actual_reports) == 16 and result["reports"] == actual_reports
reported = re.findall(r"(?m)^'([^']+)' (?:depends on axioms|does not depend on any axioms)",logs)
assert reported == list(driver.REPORT_NAMES)
assert all(set(v["axioms"]) == set(review["axiom_allowlist"]) for v in actual_reports.values())
assert "sorryAx" not in logs
summary = {"verdict":"independently_confirmed_hosted_kernel_checked","owner":prov["owner"],"source_commit":commit,
           "run":run,"job_id":job["id"],"all_job_steps_success":True,"artifact_id":art["id"],"zip_bytes":zip_path.stat().st_size,
           "zip_sha256":zip_sha,"zip_members":len(disk),"manifest_entries_verified":len(manifest),
           "five_immutable_sources":review["candidate_files"],"dependency_object_readbacks":deps,
           "provenance":prov,"recomputed_replay_input_sha256":review["assembled_replay_sha256"],
           "actual_invocations":phases,"environment":env,"pinned_formal_conjectures_commit":oldenv["pins"]["formal_conjectures_commit"],
           "reports_in_actual_compile_log":len(reported),"ordered_names":reported,"axioms_for_every_report":review["axiom_allowlist"],
           "unchanged_owner_gate_replayed":True,"frozen_adapter_commit_object_rehashed":True,
           "kernel_log_warnings":[s for s in logs.splitlines() if "warning:" in s],"local_lean_execution":False,
           "catalog_closure":False,"asymptotic_ratio_claim":False}
(HERE/"NORMALIZED_HOSTED_AUDIT.json").write_text(json.dumps(summary,indent=2)+"\n")
print(len(reported),"reports, both exact subprocesses returned zero, unchanged owner gate passed")
