#!/usr/bin/env python3
"""Authenticate actual reader constants and immutable controls; no artifact execution."""
from pathlib import Path
import ast
import datetime
import hashlib
import json
import subprocess

HERE = Path(__file__).resolve().parent
GROUP = HERE.parents[1]
REPO = GROUP.parents[3]
FORMAL = REPO.parent / "lean-runtime/formal-conjectures"
BOUND = GROUP / "reader/bound/run-49219526109-attempt-1"
LIVE = REPO.parent / "audit/group512-reviewer-live-8738"
HEAD = "9f84ae6f5f256cb9541eacce6336618f1ccb6c16"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
BRANCH = "swarm/problem-Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2"
VALUES = {"RUN": 49219526109, "ATTEMPT": 1, "WORKFLOW": 453032608, "JOB": 151417703990, "HEAD": HEAD}
PINS = {
    "source-check.py": "f2201e4029e3c728003c09087d70d2e613c130203d23cdb809dfe8b0e951c696",
    "source-request.json": "99416af68c43390171f062a43139cf3a7a2b5243fb3c3d0efc6a50394f80a416",
    "source-workflow.yml": "d341c6a9f74ce8e891240ebb15ebf27750cd3e709b83dc2eaa17ea6ab55c0d33",
    "formal-lakefile.toml": "738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c"}


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def git(repo, commit, path):
    return subprocess.check_output(["git", "-C", str(repo), "show", commit + ":" + path])


def verify(raw, record):
    assert identity(raw) == {k: record[k] for k in ("bytes", "sha256", "git_blob")}


def validate_metadata(run, jobs, workflow):
    assert run["id"] == VALUES["RUN"] and run["run_attempt"] == 1 and run["head_sha"] == HEAD
    assert run["head_commit"]["id"] == HEAD
    assert run["workflow_id"] == VALUES["WORKFLOW"] and run["event"] == "push"
    assert run["repository"]["full_name"] == "tharunekam/math-work"
    assert run["head_branch"] == BRANCH and run["path"] == ".github/workflows/e107-packet-group512-8738.yml"
    assert workflow["id"] == VALUES["WORKFLOW"] and workflow["state"] == "active" and workflow["path"] == run["path"]
    assert jobs["total_count"] == len(jobs["jobs"]) == 1
    job = jobs["jobs"][0]
    assert job["id"] == VALUES["JOB"] and job["run_id"] == VALUES["RUN"]
    assert job["run_attempt"] == 1 and job["head_sha"] == HEAD
    assert job["head_branch"] == BRANCH and job["name"] == "group512-stock-and-native"
    return job


def main():
    binding_raw = (BOUND / "binding-review.json").read_bytes()
    binding = json.loads(binding_raw)
    unbound_path = "verification/e107-reduced-9538/session-8738/group512/reader/audit_artifact.py"
    unbound = git(REPO, HEAD, unbound_path)
    assert unbound == (REPO / unbound_path).read_bytes()
    assert identity(unbound)["sha256"] == "20c8a9ee57803e03965fe0fc550b44a43cdaa07872f53bf9350ccfc9225931a9"
    bound = (BOUND / "audit_artifact.py").read_bytes()
    assert identity(bound) == {"bytes": 39308, "sha256": "0d7113cb6651531feff122d6275dab80c8ffe826ad809910a0dd3340a209d262",
                               "git_blob": "cd1b20dffacf8479804482cc3600c18d29454690"}
    verify(unbound, binding["original_reviewed_reader"])
    verify(bound, binding["bound_reader"])
    verify((BOUND / "bind_reader.py").read_bytes(), binding["builder"])
    expected = unbound.decode()
    edits = []
    for name in ("RUN", "ATTEMPT", "WORKFLOW", "JOB"):
        edits.append((name + " = 0\n", name + " = " + str(VALUES[name]) + "\n"))
    edits.append(('HEAD = "' + "0" * 40 + '"\n', 'HEAD = "' + HEAD + '"\n'))
    edits += [('"' + name + '": "' + "0" * 64 + '"', '"' + name + '": "' + sha + '"') for name, sha in PINS.items()]
    assert len(edits) == len(binding["edits"]) == 9
    for (before, after), recorded in zip(edits, binding["edits"]):
        assert recorded["before"] == before and recorded["after"] == after
        assert expected.count(before) == 1 and expected.index(before) == recorded["position_before_this_edit"]
        expected = expected.replace(before, after, 1)
    assert expected.encode() == bound
    inverse = expected
    for before, after in reversed(edits):
        assert inverse.count(after) == 1
        inverse = inverse.replace(after, before, 1)
    assert inverse.encode() == unbound
    assert bound[bound.index(b"STRICT_FLAGS = "):] == unbound[unbound.index(b"STRICT_FLAGS = "):]
    parsed = ast.parse(bound.decode())
    constants = {}
    for node in parsed.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            try:
                constants[node.targets[0].id] = ast.literal_eval(node.value)
            except (TypeError, ValueError):
                pass
    assert {k: constants[k] for k in VALUES} == VALUES and constants["PINS"] == PINS

    assert len(binding["sources"]) == 4
    sources = []
    for row in binding["sources"]:
        repo = FORMAL if row["name"] == "formal-lakefile.toml" else REPO
        assert row["commit"] == (FC if repo == FORMAL else HEAD)
        raw = git(repo, row["commit"], row["source_path"])
        assert raw == (BOUND / "sources" / row["name"]).read_bytes()
        verify(raw, row)
        assert identity(raw)["sha256"] == PINS[row["name"]]
        sources.append(row)
    request = json.loads((BOUND / "sources/source-request.json").read_bytes())
    assert request["enabled"] is True and request["session"] == "sess-20261214-0409-8738"
    assert request["runtime"]["commit"] == FC
    initial = {}
    for row in binding["metadata"]:
        raw = (BOUND / "metadata" / row["name"]).read_bytes()
        verify(raw, row)
        initial[row["name"]] = json.loads(raw)
    initial_job = validate_metadata(initial["run-initial.json"], initial["jobs-initial.json"], initial["workflow.json"])
    independent = {}
    live_records = []
    (HERE / "live-api").mkdir(exist_ok=True)
    for name in ("run.json", "jobs.json", "workflow.json"):
        raw = (LIVE / name).read_bytes()
        independent[name] = json.loads(raw)
        (HERE / "live-api" / name).write_bytes(raw)
        live_records.append({"name": name, **identity(raw)})
    independent_job = validate_metadata(independent["run.json"], independent["jobs.json"], independent["workflow.json"])
    assert binding["head"] == HEAD and binding["run"] == VALUES["RUN"] and binding["attempt"] == 1
    assert binding["workflow"] == VALUES["WORKFLOW"] and binding["job"] == VALUES["JOB"]
    assert binding["artifact_reader_main_executed"] is binding["lean_acceptance_claimed"] is False
    assert binding["group512_closed"] is binding["all_990_closed"] is False

    report = {
        "status": "ACTUAL_READER_BINDING_REVIEW_PASS_FINAL_ARTIFACT_PENDING",
        "reviewer": "/root/audit_prs", "session_id": "sess-20261214-0409-8738",
        "reviewed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "binding_review": identity(binding_raw), "bound_reader": identity(bound), "reviewed_unbound_reader": identity(unbound),
        "actual_identity": VALUES, "run_url": "https://github.com/tharunekam/math-work/actions/runs/49219526109",
        "exact_reversible_constant_only_edits": 9,
        "entire_acceptance_logic_from_STRICT_FLAGS_byte_identical": True,
        "immutable_source_controls_independently_read_from_git": sources,
        "independent_connector_API_snapshots": live_records,
        "initial_and_independent_API_identity_checks_pass": True,
        "observed_initial_status": initial["run-initial.json"]["status"],
        "observed_independent_status": independent["run.json"]["status"],
        "independent_job_status": independent_job["status"],
        "independent_active_step": next((s["name"] for s in independent_job["steps"] if s["status"] == "in_progress"), None),
        "review_script": identity(Path(__file__).read_bytes()),
        "reader_main_executed": False, "artifact_authenticated": False,
        "Lean_or_kernel_executed": False, "new_CI_started_by_reviewer": False,
        "Group512_acceptance_claimed": False, "root_problem_proved": False, "all_990_proved": False,
        "next_required_evidence": "Direct final run/jobs/artifact API objects for this exact attempt, the original artifact ZIP, and the frozen controls above. Execute the bound reader only against those actual final inputs; source binding and an in-progress workflow are not proof acceptance."}
    destination = HERE / "review.json"
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "report": str(destination.relative_to(REPO)),
                      "identity": identity(destination.read_bytes()), "bound_reader": identity(bound)}, indent=2))


if __name__ == "__main__":
    main()
