#!/usr/bin/env python3
"""Reproduce independent connector-bound reader checks without running reader main."""
from pathlib import Path
import ast
import datetime
import hashlib
import json

HERE = Path(__file__).resolve().parent
GROUP = HERE.parents[1]
HEAD = "7b6161b194ea9d029843578b0a2d9cc40ff74278"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
BRANCH = "swarm/problem-Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2"
WORKFLOW_PATH = ".github/workflows/e107-packet-group768-8738.yml"
VALUES = {"RUN": 49223325015, "ATTEMPT": 1, "WORKFLOW": 453056601, "JOB": 151429763580, "HEAD": HEAD}
PINS = {
    "source-check.py": "a935bad13a79b5103cc26e07f7575c020613afaa270deb087380d53555b52e57",
    "source-request.json": "dfd2c9b372ed776c99b4986e22f5f1e4067b8c363a1e1cdb0b76b4eafcee1673",
    "source-workflow.yml": "0d643434814824b03fa1f3c7b52acbf46a82f01f8f58a89ee7a03eb2f6aec808",
    "formal-lakefile.toml": "738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c"}
EXPECTED_UNBOUND = {"bytes": 39221, "sha256": "04fd476782d14e28bbb254d6c2a18d9797943d17d18b5fdd01591781fbcc4111",
                    "git_blob": "178c4e712714ea799f432f567cde7227245588e2"}
EXPECTED_BOUND = {"bytes": 39250, "sha256": "29275a831cfcf61d580b951a8b13e6de1b7181e89b6f1afe44b0ce5a6c997569",
                  "git_blob": "27d1b087e28de4c723d5586d2123473d86a37c55"}
META_PINS = {
    "run.json": "f1fb0a51cf223eb967d969eeec65b43f9f525bd4d0e785cb4a4fd0b6e0a0699d",
    "jobs.json": "aa45b54945d63f56d74e5d3332b3761176e34b65cfdcad91aff2f2d57437f81b",
    "workflow.json": "74b2c7ef77d3af29a2cfe2ca4f3a506332fc9ed0de24db2d7bb6a5907e24d817"}


def fp(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def pin(row):
    return {key: row[key] for key in ("bytes", "sha256", "git_blob")}


def main():
    index_raw = (HERE / "retrieval-index.json").read_bytes()
    assert fp(index_raw)["sha256"] == "ea201a807697a362c573a3e29b36207d5766dede75e72a8245aac1ba8d96cfe3"
    index = json.loads(index_raw)
    assert len(index["sources"]) == 5
    source_paths = {
        "unbound-reader.py": "verification/e107-reduced-9538/session-8738/group768/reader/audit_artifact.py",
        "source-check.py": "verification/e107-reduced-9538/session-8738/group768/gate/check.py",
        "source-request.json": "verification/e107-reduced-9538/session-8738/group768/gate/request.json",
        "source-workflow.yml": WORKFLOW_PATH,
        "formal-lakefile.toml": "lakefile.toml"}
    for row in index["sources"]:
        name = row["name"]
        raw = (HERE / "sources" / name).read_bytes()
        assert fp(raw) == pin(row)
        assert row["path"] == source_paths[name]
        assert row["ref"] == (FC if name == "formal-lakefile.toml" else HEAD)
        assert row["repo"] == ("google-deepmind/formal-conjectures" if name == "formal-lakefile.toml" else "tharunekam/math-work")
        assert fp(raw)["sha256"] == (EXPECTED_UNBOUND["sha256"] if name == "unbound-reader.py" else PINS[name])
    assert {row["name"] for row in index["sources"]} == set(source_paths)
    unbound = (HERE / "sources/unbound-reader.py").read_bytes()
    bound = (HERE / "sources/bound-reader.py").read_bytes()
    assert fp(unbound) == EXPECTED_UNBOUND and fp(bound) == EXPECTED_BOUND
    assert pin(index["bound_blob"]) == EXPECTED_BOUND
    assert index["bound_blob"]["url"] == "https://api.github.com/repos/tharunekam/math-work/git/blobs/" + EXPECTED_BOUND["git_blob"]
    prior_raw = (GROUP / "source-review/unbound-reader/review.json").read_bytes()
    assert fp(prior_raw)["sha256"] == "63ca8b3b75f920e994a502a1b98dae50f2d3e0afde309209bf8045ae4e505ef6"

    expected = unbound.decode()
    edits = [(name + " = 0\n", name + " = " + str(VALUES[name]) + "\n") for name in ("RUN", "ATTEMPT", "WORKFLOW", "JOB")]
    edits.append(('HEAD = "' + "0" * 40 + '"\n', 'HEAD = "' + HEAD + '"\n'))
    edits += [('"' + name + '": "' + "0" * 64 + '"', '"' + name + '": "' + digest + '"') for name, digest in PINS.items()]
    assert len(edits) == 9
    positions = []
    for before, after in edits:
        assert expected.count(before) == 1
        positions.append({"before": before, "after": after, "position_before_this_edit": expected.index(before)})
        expected = expected.replace(before, after, 1)
    assert expected.encode() == bound
    inverse = expected
    for before, after in reversed(edits):
        assert inverse.count(after) == 1
        inverse = inverse.replace(after, before, 1)
    assert inverse.encode() == unbound
    assert bound[bound.index(b"STRICT_FLAGS = "):] == unbound[unbound.index(b"STRICT_FLAGS = "):]
    parent_packet = GROUP / "reader/bound/run-49223325015-attempt-1"
    parent_binding_raw = (parent_packet / "binding-review.json").read_bytes()
    parent_binding = json.loads(parent_binding_raw)
    assert (parent_packet / "audit_artifact.py").read_bytes() == bound
    assert pin(parent_binding["original_reviewed_reader"]) == EXPECTED_UNBOUND
    assert parent_binding["bound_reader"] == EXPECTED_BOUND and parent_binding["edits"] == positions
    assert parent_binding["acceptance_logic_byte_identical"] is parent_binding["exact_inverse"] is True
    assert fp((parent_packet / "bind_reader.py").read_bytes()) == parent_binding["builder"]
    for key, value in (("head", HEAD), ("run", VALUES["RUN"]), ("attempt", 1),
                       ("workflow", VALUES["WORKFLOW"]), ("job", VALUES["JOB"])):
        assert parent_binding[key] == value
    assert len(parent_binding["sources"]) == 4
    for row in parent_binding["sources"]:
        name = row["name"]
        source = (parent_packet / "sources" / name).read_bytes()
        assert source == (HERE / "sources" / name).read_bytes() and fp(source) == pin(row)
        assert row["commit"] == (FC if name == "formal-lakefile.toml" else HEAD)
        assert row["source_path"] == source_paths[name]
    parent_metadata = {}
    for row in parent_binding["metadata"]:
        source = (parent_packet / "metadata" / row["name"]).read_bytes()
        assert fp(source) == pin(row)
        parent_metadata[row["name"]] = json.loads(source)
    initial_run, initial_jobs, initial_workflow = (parent_metadata[name] for name in ("run-initial.json", "jobs-initial.json", "workflow.json"))
    assert initial_run["id"] == VALUES["RUN"] and initial_run["head_sha"] == HEAD and initial_run["run_attempt"] == 1
    assert initial_run["workflow_id"] == VALUES["WORKFLOW"] and initial_run["head_branch"] == BRANCH
    assert initial_run["event"] == "push" and initial_run["repository"]["full_name"] == "tharunekam/math-work"
    assert initial_run["path"] == WORKFLOW_PATH and initial_run["head_commit"]["id"] == HEAD
    assert initial_jobs["total_count"] == len(initial_jobs["jobs"]) == 1
    initial_job = initial_jobs["jobs"][0]
    assert initial_job["id"] == VALUES["JOB"] and initial_job["run_id"] == VALUES["RUN"] and initial_job["run_attempt"] == 1
    assert initial_job["head_sha"] == HEAD and initial_job["name"] == "group768-stock-and-native"
    assert initial_workflow["id"] == VALUES["WORKFLOW"] and initial_workflow["path"] == WORKFLOW_PATH
    assert initial_workflow["state"] == "active"
    for key in ("artifact_reader_main_executed", "lean_acceptance_claimed", "group768_closed", "all_990_closed"):
        assert parent_binding[key] is False
    constants = {}
    parsed = ast.parse(bound)
    for node in parsed.body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            try:
                constants[node.targets[0].id] = ast.literal_eval(node.value)
            except (TypeError, ValueError):
                pass
    assert {key: constants[key] for key in VALUES} == VALUES and constants["PINS"] == PINS
    predicate_count = sum(isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "need"
                          for node in ast.walk(parsed))
    assert predicate_count == 117
    assert constants["ALLOWED"] == {"propext", "Classical.choice", "Quot.sound"}
    assert constants["STRICT_FLAGS"] == ["--root=.", "-j1", "-M24000", "-DElab.async=false", "-DwarningAsError=true",
                                         "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "--json"]
    request = json.loads((HERE / "sources/source-request.json").read_bytes())
    assert request["enabled"] is True and request["session"] == "sess-20261214-0409-8738"
    assert request["runtime"]["commit"] == FC and request["workflow_path"] == WORKFLOW_PATH
    assert [row["hypothesis_count"] for row in request["stages"]] == [4, 2, 3, 0, 0, 0]
    assert len(request["stages"]) == 6 and len(request["validation_sources"]) == 4 and len(request["audits"]) == 4

    metadata = {}
    assert {row["name"] for row in index["metadata"]} == set(META_PINS)
    for row in index["metadata"]:
        raw = (HERE / "live-api" / row["name"]).read_bytes()
        assert fp(raw) == pin(row) and fp(raw)["sha256"] == META_PINS[row["name"]]
        metadata[row["name"]] = json.loads(raw)
    run, jobs, workflow = metadata["run.json"], metadata["jobs.json"], metadata["workflow.json"]
    assert run["id"] == VALUES["RUN"] and run["run_attempt"] == 1 and run["head_sha"] == HEAD
    assert run["head_commit"]["id"] == HEAD
    assert run["workflow_id"] == VALUES["WORKFLOW"] and run["event"] == "push"
    assert run["repository"]["full_name"] == "tharunekam/math-work"
    assert run["head_branch"] == BRANCH and run["path"] == WORKFLOW_PATH
    assert workflow["id"] == VALUES["WORKFLOW"] and workflow["state"] == "active" and workflow["path"] == WORKFLOW_PATH
    assert jobs["total_count"] == len(jobs["jobs"]) == 1
    job = jobs["jobs"][0]
    assert job["id"] == VALUES["JOB"] and job["run_id"] == VALUES["RUN"] and job["run_attempt"] == 1
    assert job["head_sha"] == HEAD and job["head_branch"] == BRANCH and job["name"] == "group768-stock-and-native"

    report = {
        "status": "ACTUAL_READER_BINDING_REVIEW_PASS_FINAL_ARTIFACT_PENDING",
        "reviewer": "/root/audit_prs", "session_id": "sess-20261214-0409-8738",
        "reviewed_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "actual_identity": VALUES, "run_url": run["html_url"],
        "bound_reader": EXPECTED_BOUND, "reviewed_unbound_reader": EXPECTED_UNBOUND,
        "prior_independent_unbound_review": fp(prior_raw), "retrieval_index": fp(index_raw),
        "parent_materialized_binding_review": fp(parent_binding_raw),
        "parent_materialized_builder": parent_binding["builder"],
        "parent_packet_reader_and_four_controls_match_independent_Git_retrievals": True,
        "parent_initial_and_independent_API_identities_both_authenticated": True,
        "independent_source_retrievals": index["sources"], "independent_bound_Git_blob_readback": index["bound_blob"],
        "independent_direct_API_snapshots": index["metadata"],
        "exact_reversible_constant_only_edits": positions,
        "entire_acceptance_logic_from_STRICT_FLAGS_byte_identical": True,
        "need_predicate_count_unchanged": predicate_count,
        "standard_axioms_strict_flags_resources_import_controls_unchanged": True,
        "connector_UTF8_SHA256_and_Git_SHA1_matches_native_hashlib": True,
        "recovery_note": "Independent connector retrieval and pure-JavaScript hash checks completed during executor outage; after the shared workspace was restored, these exact fetched bytes were materialized and confirmed with Python hashlib. No competing clone or reader execution occurred.",
        "observed_run_status": run["status"], "observed_job_status": job["status"],
        "observed_active_step": next((step["name"] for step in job["steps"] if step["status"] == "in_progress"), None),
        "review_script": fp(Path(__file__).read_bytes()),
        "reader_main_executed": False, "artifact_authenticated": False,
        "Lean_or_kernel_executed": False, "new_CI_started_by_reviewer": False,
        "Group768_acceptance_claimed": False, "root_problem_proved": False, "all_990_proved": False,
        "next_required_evidence": "Final direct run/jobs/artifact API objects for this exact attempt, the original artifact ZIP, and these immutable controls. Execute the reviewed bound reader only against those actual inputs before claiming stock/compiler/kernel acceptance."}
    destination = HERE / "review.json"
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": report["status"], "review": fp(destination.read_bytes()),
                      "bound_reader": EXPECTED_BOUND, "need_predicates": predicate_count}))


if __name__ == "__main__":
    main()
