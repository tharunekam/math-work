#!/usr/bin/env python3
"""Build the isolated GPath support verifier from accepted frozen controls."""
import argparse
import ast
import difflib
import hashlib
import json
from pathlib import Path
import subprocess

SESSION = "sess-20261211-2255-82f0"
BASE = "32d9304523068a7ce8befc6c5cf74dddf3ad68b6"
OLD = "verification/erdos128/session-82f0/harness"
NEW = "verification/erdos128/session-82f0/gpath-support/harness"
WORKFLOW = ".github/workflows/erdos128-gpath-support-session-82f0.yml"
SCOPE = "bind-gpath11-to-original-heavy-supports"


def binding(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", required=True)
    repo = Path(parser.parse_args().repository).resolve()
    out = repo / NEW
    out.mkdir(parents=True, exist_ok=True)

    def original(path):
        return subprocess.check_output(["git", "show", BASE + ":" + path], cwd=repo)

    origins = {}
    for name in ("common.py", "prepare.py", "pins.json"):
        data = original(OLD + "/" + name)
        (out / name).write_bytes(data)
        origins[name] = binding(data)
    old = original(OLD + "/run.py").decode()
    changes = [
        ("Replay a frozen E128 support lemma; this is not the registered stock checker.",
         "Replay the frozen conditional GPath support adapter; this is not the registered stock checker."),
        ("E128 alternate-heavy donor support lemma only",
         "E128 GPath11 conditional original support and rounding adapter only"),
        ("E128_DONOR_SUPPORT", "E128_GPATH_SUPPORT"),
        ('result["alpha"] = request["alpha"]',
         'result["support_scope"] = request["support_scope"]'),
        ("# Every proof and donor input is read from one immutable source tree.",
         "# Every proof and adapter input is read from one immutable source tree."),
        ("# Current working-tree bytes may already be a later alpha milestone.",
         "# Current working-tree bytes may already contain a later adapter milestone."),
        ('if not path.startswith(("lemmas/E128Session82f0/",\n'
         '                                    "verification/erdos128/session-82f0/")):',
         'if not (path.startswith(("lemmas/E128Session82f0/GPathSupport/",\n'
         '                                     "verification/erdos128/session-82f0/gpath-support/"))\n'
         '                    or path in (\n'
         '                        "verification/erdos128/session-82f0/inputs/inputs/Interpolation.lean",\n'
         '                        "verification/erdos128/session-82f0/inputs/inputs/W160Mask.lean",\n'
         '                        "verification/erdos128/session-82f0/inputs/inputs/SupportLift.lean")):'),
        ("Source is outside the owned E128 packet",
         "Source is outside the owned GPathSupport packet and three exact original inputs"),
        ("Exact conditional support lemma passed strict compilation, ",
         "Exact conditional GPath support adapter passed strict compilation, "),
        ("E128_SUPPORT_VERIFICATION_PASSED", "E128_GPATH_SUPPORT_VERIFICATION_PASSED"),
    ]
    new = old
    for before, after in changes:
        assert new.count(before) == 1, before
        new = new.replace(before, after)
    restored = new
    for before, after in reversed(changes):
        assert restored.count(after) == 1, after
        restored = restored.replace(after, before)
    assert restored == old
    ast.parse(new)
    (out / "run.py").write_bytes(new.encode())
    origins["run.py"] = binding(old.encode())
    diff = "".join(difflib.unified_diff(old.splitlines(True), new.splitlines(True),
                                      fromfile=OLD + "/run.py", tofile=NEW + "/run.py"))
    (out / "scope-copy.diff").write_bytes(diff.encode())

    workflow = json.loads(original(".github/workflows/erdos128-session-82f0.yml"))
    workflow["name"] = "E128 GPath: exact conditional support adapter"
    workflow["on"]["push"]["paths"] = [WORKFLOW, NEW + "/active.json"]
    workflow["concurrency"]["group"] = "e128-gpath-support-session-82f0-${{ github.sha }}"
    job = workflow["jobs"].pop("support")
    workflow["jobs"]["gpath-support"] = job
    steps = job["steps"]
    steps[0]["with"]["sparse-checkout"] = NEW
    for step in steps:
        if "run" in step:
            step["run"] = (step["run"].replace(OLD, NEW)
                           .replace('["alpha"]', '["support_scope"]')
                           .replace("e12882-toolchain", "e12882-gpath-toolchain")
                           .replace("e12882-formal", "e12882-gpath-formal")
                           .replace("e128-environment", "e128-gpath-environment")
                           .replace("e128-verification", "e128-gpath-verification"))
    artifact = steps[-1]["with"]
    artifact["name"] = "e128-gpath-support-session-82f0-${{ github.run_id }}-${{ github.run_attempt }}"
    artifact["path"] = "e128-gpath-environment\ne128-gpath-verification\ncontrol/" + NEW
    raw = (json.dumps(workflow, indent=2) + "\n").encode()
    (out / "workflow.draft.json").write_bytes(raw)

    report = {
        "session_id": SESSION, "kind": "SCOPE_ONLY_VERIFIER_COPY_BYTE_COMPARISON",
        "base_control_commit": BASE, "original_controls": origins,
        "copied_controls": {n: binding((out / n).read_bytes()) for n in origins},
        "exact_allowed_runner_replacements": [{"before": a, "after": b} for a, b in changes],
        "reversing_only_allowed_replacements_recovers_original_runner": True,
        "common_prepare_pins_byte_identical": True,
        "strict_compiler_fresh_kernel_type_object_source_axiom_gates_changed": False,
        "source_allowlist_narrowed_to_owned_paths_and_three_exact_original_files": True,
        "new_request_kind": "E128_GPATH_SUPPORT", "new_scope_field": "support_scope",
        "required_support_scope": SCOPE, "workflow_draft": binding(raw),
        "workflow_path_claimed": WORKFLOW, "live_workflow_written": False,
        "active_selector_written": False, "hosted_or_Lean_acceptance": False,
        "original_donor_remains_explicit_premise": True,
    }
    (out / "scope-copy-review.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"session_id": SESSION, "output": str(out), "run": binding(new.encode()),
                      "workflow": binding(raw)}, indent=2))


if __name__ == "__main__":
    main()
