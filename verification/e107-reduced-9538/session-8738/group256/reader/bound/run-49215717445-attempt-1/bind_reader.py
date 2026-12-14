#!/usr/bin/env python3
"""Bind the reviewed reader to actual Group256 run metadata and Git sources."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[6]
HEAD = "beaf2d28b5cf673e6ff11abd3f3de3d85aef665d"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
RUN, ATTEMPT, WORKFLOW, JOB = 49215717445, 1, 453010608, 151405555881
BASE = "verification/e107-reduced-9538/session-8738/group256"
UNBOUND = BASE + "/reader/audit_artifact.py"
UNBOUND_SHA = "eaea77f6a6f1041babf1ae4832cdd2546f250c25e281e11b6566aac709f5dff0"


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def git_bytes(repo, commit, path):
    return subprocess.check_output(["git", "-C", str(repo), "show", commit + ":" + path])


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--formal-repo", type=Path, default=REPO.parent / "lean-runtime/formal-conjectures")
    args = cli.parse_args()
    metadata = {name: json.loads((HERE / "metadata" / name).read_bytes())
                for name in ("run-initial.json", "jobs-initial.json", "workflow.json")}
    run, jobs, workflow = (metadata[n] for n in metadata)
    assert run["id"] == RUN and run["run_attempt"] == ATTEMPT and run["head_sha"] == HEAD
    assert run["workflow_id"] == WORKFLOW and run["event"] == "push"
    assert run["repository"]["full_name"] == "tharunekam/math-work"
    assert run["head_branch"] == "swarm/problem-Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2"
    assert run["path"] == ".github/workflows/e107-packet-group256-8738.yml"
    assert workflow["id"] == WORKFLOW and workflow["path"] == run["path"] and workflow["state"] == "active"
    assert len(jobs["jobs"]) == 1
    job = jobs["jobs"][0]
    assert job["id"] == JOB and job["run_id"] == RUN and job["head_sha"] == HEAD
    assert job["run_attempt"] == ATTEMPT and job["name"] == "group256-stock-and-native"
    unbound = git_bytes(REPO, HEAD, UNBOUND)
    assert identity(unbound)["sha256"] == UNBOUND_SHA
    assert (REPO / UNBOUND).read_bytes() == unbound
    pins = {
        "source-check.py": (REPO, HEAD, BASE + "/gate/rebound/check.py", "324a3de3828a1e17a44a9a48af4758994e50afa91c9edb3037b5e4ac7047ac66"),
        "source-request.json": (REPO, HEAD, BASE + "/gate/rebound/request.json", "69bd874cbc1c58ecbda77cbb0eed912c10191574e3993c7398b58b548a507f58"),
        "source-workflow.yml": (REPO, HEAD, run["path"], "825f7335a66805fffbf09728a8a4e21dbbdec113ed2d5fc3ad2e5765c8adef42"),
        "formal-lakefile.toml": (args.formal_repo, FC, "lakefile.toml", "738c804c3de5a7e7146e87ae08e0274dd117d52f477e08cd3dd9f3260cdc579c"),
    }
    records = []
    (HERE / "sources").mkdir(exist_ok=True)
    text = unbound.decode()
    edits = []

    def replace(before, after):
        nonlocal text
        assert text.count(before) == 1
        position = text.index(before)
        edits.append({"position_before_this_edit": position, "before": before, "after": after})
        text = text.replace(before, after)

    for name, value in (("RUN", RUN), ("ATTEMPT", ATTEMPT), ("WORKFLOW", WORKFLOW), ("JOB", JOB)):
        replace(name + " = 0\n", name + " = " + str(value) + "\n")
    replace('HEAD = "' + "0" * 40 + '"\n', 'HEAD = "' + HEAD + '"\n')
    for name, (repo, commit, path, sha) in pins.items():
        raw = git_bytes(repo, commit, path)
        assert identity(raw)["sha256"] == sha
        (HERE / "sources" / name).write_bytes(raw)
        records.append({"name": name, "commit": commit, "source_path": path, **identity(raw)})
        replace('"' + name + '": "' + "0" * 64 + '"', '"' + name + '": "' + sha + '"')
    assert len(edits) == 9
    inverse = text
    for edit in reversed(edits):
        pos = edit["position_before_this_edit"]
        assert inverse[pos:pos + len(edit["after"])] == edit["after"]
        inverse = inverse[:pos] + edit["before"] + inverse[pos + len(edit["after"]):]
    assert inverse.encode() == unbound
    assert text[text.index("STRICT_FLAGS = "):] == unbound.decode()[unbound.decode().index("STRICT_FLAGS = "):]
    ast.parse(text)
    (HERE / "audit_artifact.py").write_text(text)
    request = json.loads((HERE / "sources/source-request.json").read_bytes())
    assert request["enabled"] is True and request["session"] == "sess-20261214-0409-8738"
    report = {
        "status": "BOUND_ACTUAL_IDENTITIES_PENDING_FINAL_ARTIFACT_AUTHENTICATION",
        "session_id": "sess-20261214-0409-8738", "head": HEAD,
        "run": RUN, "attempt": ATTEMPT, "workflow": WORKFLOW, "job": JOB,
        "run_url": "https://github.com/tharunekam/math-work/actions/runs/" + str(RUN),
        "original_reviewed_reader": {"path": UNBOUND, **identity(unbound)},
        "bound_reader": identity(text.encode()), "edits": edits,
        "acceptance_logic_byte_identical": True, "exact_inverse": True,
        "sources": records,
        "metadata": [{"name": n, **identity((HERE / "metadata" / n).read_bytes())} for n in metadata],
        "builder": identity(Path(__file__).read_bytes()),
        "initial_observation_status": run["status"],
        "artifact_reader_main_executed": False, "lean_acceptance_claimed": False,
        "group256_closed": False, "all_990_closed": False,
        "next_step": "Independently review these actual bindings; after completion obtain direct final run/jobs/artifact API objects and original ZIP, then execute this reader against them."
    }
    (HERE / "binding-review.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: report[k] for k in ("status", "head", "run", "job", "bound_reader", "acceptance_logic_byte_identical")}, indent=2))


if __name__ == "__main__":
    main()
