#!/usr/bin/env python3
"""Build the isolated scope-only MeshNodes verifier from frozen accepted controls."""
import argparse
import ast
import difflib
import hashlib
import json
from pathlib import Path
import subprocess

BASE = "32d9304523068a7ce8befc6c5cf74dddf3ad68b6"
OLD = "verification/erdos128/session-82f0/harness"
NEW = "verification/erdos128/session-82f0/mesh-repair/harness"
WORKFLOW = ".github/workflows/erdos128-mesh-repair-session-82f0.yml"
SESSION = "sess-20261211-2255-82f0"

def binding(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", required=True)
    args = parser.parse_args()
    repo = Path(args.repository).resolve()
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
      ('Replay a frozen E128 support lemma; this is not the registered stock checker.',
       'Replay the frozen E128 MeshNodes bridge; this is not the registered stock checker.'),
      ('E128 alternate-heavy donor support lemma only', 'E128 MeshNodes composition bridge and original leaf/branch contracts only'),
      ('E128_DONOR_SUPPORT', 'E128_MESH_REPAIR'),
      ('result["alpha"] = request["alpha"]', 'result["repair_scope"] = request["repair_scope"]'),
      ('# Every proof and donor input is read from one immutable source tree.', '# Every proof and mesh input is read from one immutable source tree.'),
      ('# Current working-tree bytes may already be a later alpha milestone.', '# Current working-tree bytes may already contain a later repair milestone.'),
      ('"lemmas/E128Session82f0/",', '"lemmas/E128Session82f0/MeshRepair/",'),
      ('"verification/erdos128/session-82f0/"', '"verification/erdos128/session-82f0/mesh-repair/"'),
      ('Source is outside the owned E128 packet', 'Source is outside the owned E128 MeshRepair packet'),
      ('Exact conditional support lemma passed strict compilation, ', 'Exact original MeshNodes leaf/branch closure passed strict compilation, '),
      ('E128_SUPPORT_VERIFICATION_PASSED', 'E128_MESH_REPAIR_VERIFICATION_PASSED'),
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
    diff = "".join(difflib.unified_diff(old.splitlines(True), new.splitlines(True), fromfile=OLD + "/run.py", tofile=NEW + "/run.py"))
    (out / "scope-copy.diff").write_bytes(diff.encode())
    workflow = json.loads(original(".github/workflows/erdos128-session-82f0.yml"))
    workflow["name"] = "E128 MeshNodes: exact composition bridge replay"
    workflow["on"]["push"]["paths"] = [WORKFLOW, NEW + "/active.json"]
    workflow["concurrency"]["group"] = "e128-mesh-repair-session-82f0-${{ github.sha }}"
    job = workflow["jobs"].pop("support")
    workflow["jobs"]["mesh-repair"] = job
    steps = job["steps"]
    steps[0]["with"]["sparse-checkout"] = NEW
    for step in steps:
        if "run" in step:
            step["run"] = (step["run"].replace(OLD, NEW)
                           .replace('["alpha"]', '["repair_scope"]')
                           .replace('e12882-toolchain', 'e12882-mesh-toolchain')
                           .replace('e12882-formal', 'e12882-mesh-formal')
                           .replace('e128-environment', 'e128-mesh-environment')
                           .replace('e128-verification', 'e128-mesh-verification'))
    artifact = steps[-1]["with"]
    artifact["name"] = "e128-mesh-repair-session-82f0-${{ github.run_id }}-${{ github.run_attempt }}"
    artifact["path"] = "e128-mesh-environment\ne128-mesh-verification\ncontrol/" + NEW
    workflow_raw = (json.dumps(workflow, indent=2) + "\n").encode()
    (out / "workflow.draft.json").write_bytes(workflow_raw)
    report = {"session_id": SESSION, "kind": "SCOPE_ONLY_VERIFIER_COPY_BYTE_COMPARISON", "base_control_commit": BASE,
      "original_controls": origins, "copied_controls": {n: binding((out / n).read_bytes()) for n in origins},
      "exact_allowed_runner_replacements": [{"before": a, "after": b} for a,b in changes],
      "reversing_only_allowed_replacements_recovers_original_runner": True,
      "common_prepare_pins_byte_identical": True,
      "strict_compiler_fresh_kernel_type_object_source_axiom_gates_changed": False,
      "source_allowlist_narrowed_to_owned_MeshRepair_and_mesh_repair_paths": True,
      "new_request_kind": "E128_MESH_REPAIR", "new_scope_field": "repair_scope",
      "required_repair_scope": "repair-meshnodes-composition-bridge",
      "workflow_draft": binding(workflow_raw), "workflow_path_claimed": WORKFLOW,
      "live_workflow_written": False, "active_selector_written": False, "hosted_or_Lean_acceptance": False}
    (out / "scope-copy-review.json").write_bytes((json.dumps(report,indent=2) + "\n").encode())
    print(json.dumps({"output":str(out), "run":binding(new.encode()), "workflow":binding(workflow_raw)},indent=2))

if __name__ == "__main__":
    main()
