#!/usr/bin/env python3
"""Reproduce the exact recovered Group657 reader. No Lean or artifact execution."""
import argparse
import ast
import difflib
import hashlib
import json
import os
from pathlib import Path
import subprocess

RECIPE_SHA = "f084995ca111d945aa1f9fcdcabcdacfd273e0f5efb30a41f710c68f44ecd3d8"
README = '# Group657 exact artifact reader\n\nThe recovered reader is byte-identical to the previously prepared 54,079-byte version: SHA256 `9ebbdefe922448ec97eb91fc17bc24db322ea4f881f00cd74fb37c5713f7bc65`, Git blob `5e95ff5d9d076914d2af4c0d771ce4615caa6851`. The old scratch preparation receipt was lost with the executor mount. `recovery.json` records the new replay separately; it does not represent a completed artifact authentication.\n\n## Scope and exact inventory\n\nThe only prospective conclusion is the original third-quadrant.H2 for cases [657,716). The frozen request requires seven stock stages, 17 strict compiler/kernel pairs, 21 exact type examples, 37 ordered axiom reports, 41 command receipts and 123 raw stdout/stderr/resource files. Its original premise inventory is [4,3,4,0,0,0,0]. Four original leaves, four namespace copies and the unconditional composition retain exact source identities. No larger quadrant, all990, root theorem or publication claim follows from preparing this reader.\n\nThe Group0 reader53fd is the immutable baseline. Eleven bounded substitutions reconstruct the reviewed Group434 reader65e8; the explicit four-leaf substitutions and restrictive run guard produce the exact Group657 reader9ebb. `adaptation.json` lists every substitution and count. `adaptation.patch` and `binding.patch` make the full differential reviewable. All 17 safety/archive/receipt/source helper ASTs remain unchanged. The complete inverse restores every byte of Group0.\n\n## Actual binding\n\nThe frozen activation is `aa9e66dfae21b9dabf6a29ac703c0dd899a1630a`, run 49222780031, attempt 1, workflow 453053233, job 151428024870. The reader requires these exact identifiers and fresh direct final API metadata. The retained metadata is the actual historical launch observation, with in-progress status. It is not final run evidence. The disabled reader in `history/unbound/` fails before opening any ZIP; the actual bound reader also fails if any supplied run identifier differs.\n\n## Recover the package\n\nPlace `reconstruct.py` and the pinned `adaptation.json` in the same directory. The reconstruction reads immutable objects from a local math-work repository, validates all input hashes, normalizes the seven genuine prior lint rows without executing them again, and writes an exact recovery package.\n\n```sh\npython3 reconstruct.py --repository LOCAL_MATH_WORK_REPO --output RECOVERY_OUTPUT\n```\n\n## Authenticate the completed original artifact\n\nUse the original downloaded ZIP and a directory containing the direct final `run-final.json`, `jobs-final.json` and `artifact.json` objects. Supply the actual artifact ID from GitHub, not a placeholder.\n\n```sh\npython3 authenticate.py ORIGINAL_ARTIFACT.zip --metadata FINAL_METADATA_DIR --repository LOCAL_MATH_WORK_REPO --activation-commit aa9e66dfae21b9dabf6a29ac703c0dd899a1630a --run-id 49222780031 --attempt 1 --workflow-id 453053233 --job-id 151428024870 --artifact-id ACTUAL_ARTIFACT_ID --report actual/independent-audit.json --text-output actual/authenticated-text\n```\n\nExit 0 requires complete authentication. Exit 1 rejects the evidence and resets proof-acceptance flags. Exit 2 preserves authenticated incomplete/setup diagnostics without accepting a theorem. No Lean process is run by this reader, and native objects are hashed rather than executed.\n\nThe unchanged checks bind the original ZIP/API digest, every ZIP member and checksum, safe paths, immutable controls and all source hashes, 103 trusted tools plus six canonical ancestors, exact runtime, stock guards and nonces, signatures and hypotheses, standard axioms, genuine canonical native object seeds, every command and resource receipt, ordered compiler/kernel results, and all before/after invariants. The full SHA inventory covers this recovery package. Authentication remains pending until a real completed artifact is supplied.\n'

def fp(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}

def dump(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--recipe", type=Path, default=Path(__file__).with_name("adaptation.json"))
    args = parser.parse_args()
    checks = []
    def need(condition, label):
        checks.append({"check": label, "passed": bool(condition)})
        if not condition:
            raise ValueError(label)
    def git(ref, path):
        return subprocess.check_output(["git", "-C", str(args.repository), "show", ref + ":" + path],
                                       env=dict(os.environ, GIT_NO_LAZY_FETCH="1"))
    recipe_bytes = args.recipe.read_bytes()
    need(hashlib.sha256(recipe_bytes).hexdigest() == RECIPE_SHA, "Exact independently recorded recovery recipe")
    recipe = json.loads(recipe_bytes)
    files = {"adaptation.json": recipe_bytes, "reconstruct.py": Path(__file__).read_bytes(), "README.md": README.encode()}
    base0 = git(recipe["baseline_commit"], recipe["baseline_path"])
    need(fp(base0) == recipe["baseline"], "Exact committed Group0 reader53fd")
    def apply(text, edits):
        for old, new, count in edits:
            need(text.count(old) == count, "Exact bounded substitution: " + old[:100])
            text = text.replace(old, new)
        return text
    base434 = apply(base0.decode(), recipe["edits_group0_to_group434"])
    need(fp(base434.encode()) == recipe["baseline434"], "Exact previously reviewed Group434 reader65e8")
    text = apply(base434, recipe["edits_group434_to_group657"])
    globals_text, guard = recipe["global_declarations"], recipe["restrictive_guard"]
    need(text.count("STRICT_FLAGS = ") == 1 and text.count("    try:\n        need(re.fullmatch") == 1,
         "Unique globals and guard insertion anchors")
    reader = text.replace("STRICT_FLAGS = ", globals_text + "STRICT_FLAGS = ")
    reader = reader.replace("    try:\n        need(re.fullmatch",
                            "    try:\n" + guard + "        need(re.fullmatch")
    need(fp(reader.encode()) == recipe["reader"], "Exact previously recorded Group657 reader9ebb, every byte")
    def helpers(source):
        return {node.name: ast.dump(node, include_attributes=False) for node in ast.walk(ast.parse(source))
                if isinstance(node, ast.FunctionDef) and node.name not in ("main", "expected_audit")}
    need(len(helpers(base434)) == 17 and helpers(base434) == helpers(reader),
         "All 17 safety/archive/receipt/source helper ASTs unchanged")
    reverse = reader.replace(globals_text, "").replace(guard, "")
    for edit_list in (recipe["edits_group434_to_group657"], recipe["edits_group0_to_group434"]):
        for old, new, count in reversed(edit_list):
            need(reverse.count(new) == count, "Exact bounded inverse: " + new[:100])
            reverse = reverse.replace(new, old)
    need(reverse.encode() == base0, "Complete reversible transformation restores the committed original")
    for dest, row in recipe["input_files"].items():
        data = git(row["commit"], row["path"])
        need(fp(data) == {key: row[key] for key in ("bytes", "sha256", "git_blob")},
             "Immutable recovery input: " + dest)
        files[dest] = data
    request = json.loads(files["frozen-gate/source-request.json"])
    actual_lint = json.loads(files["lint-provenance/audit.json"])
    normalized = dict(recipe["normalized_lint_header"])
    normalized["linter_runs"] = [{"stage": row["id"], **row} for row in actual_lint["stages"]]
    lint_bytes = dump(normalized)
    need(fp(lint_bytes)["sha256"] == recipe["pins"]["source-lint-report.json"],
         "Exact original actual-lint schema adapter")
    files["frozen-gate/source-lint-report.json"] = lint_bytes
    for name, sha in recipe["pins"].items():
        need(hashlib.sha256(files["frozen-gate/" + name]).hexdigest() == sha, "Recovered frozen input: " + name)
    stages, validation, audits = request["stages"], request["validation_sources"], request["audits"]
    inventory = recipe["inventory"]
    need([s["id"] for s in stages] == inventory["stock_ids"]
         and [s["hypothesis_count"] for s in stages] == [4, 3, 4, 0, 0, 0, 0]
         and [s["id"] for s in validation] == inventory["validation_ids"]
         and [a["id"] for a in audits] == inventory["audit_ids"], "Exact seven-stage and five-validation inventory")
    need((len(stages), len(stages) + len(validation) + len(audits),
          sum(len(a["examples"]) for a in audits), sum(len(a["axiom_names"]) for a in audits))
         == (7, 17, 21, 37) and inventory["command_count"] == 41
         and inventory["raw_stream_count"] == 123 and inventory["audit_message_count"] == 74,
         "Actual four-leaf inventory counts")
    need(validation[-1]["hypothesis_count"] == 0 and validation[-1]["target"] == inventory["exact_target"]
         and request["provenance"]["source_commit"] == recipe["source_commit"]
         and request["upstream"]["commit"] == recipe["upstream_commit"]
         and request["provenance"]["third_quadrant"]["source_commit"] == recipe["peer_quadrant_commit"],
         "Exact unconditional target and immutable source/upstream/peer pins")
    need(len(request["upstream"]["trusted_files"]) == 103 and len(request["canonical"]) == 6
         and request["proof_source_cap_bytes"] == 524288, "Trusted closure and source cap")
    run = json.loads(files["metadata-observed/run.json"])
    jobs = json.loads(files["metadata-observed/jobs.json"])
    workflow = json.loads(files["metadata-observed/workflow.json"])
    binding = recipe["binding"]
    need(run["id"] == binding["run_id"] and run["head_sha"] == binding["activation_commit"]
         and run["run_attempt"] == binding["attempt"] and run["workflow_id"] == binding["workflow_id"]
         and run["path"] == request["workflow_path"], "Actual historical direct run metadata")
    need(jobs["total_count"] == len(jobs["jobs"]) == 1
         and jobs["jobs"][0]["id"] == binding["job_id"]
         and jobs["jobs"][0]["run_id"] == binding["run_id"]
         and jobs["jobs"][0]["head_sha"] == binding["activation_commit"]
         and workflow["id"] == binding["workflow_id"] and workflow["path"] == request["workflow_path"],
         "Actual historical direct job/workflow metadata")
    binding_line = next(line for line in reader.splitlines(True) if line.startswith("RUN_BINDING = "))
    disabled = {"enabled": False, "activation_commit": None, "run_id": None,
                "attempt": None, "workflow_id": None, "job_id": None}
    unbound = reader.replace(binding_line, "RUN_BINDING = " + repr(disabled) + "\n")
    files.update({"authenticate.py": reader.encode(),
                  "baseline/authenticate-group0.py": base0,
                  "baseline/authenticate-group434.py": base434.encode(),
                  "history/unbound/authenticate.py": unbound.encode(),
                  "history/unbound/run-binding.json": dump(disabled),
                  "inventory.json": dump(inventory),
                  "live-run-binding.json": dump({**binding, "artifact_id": None,
                    "status": "ACTUAL_RUN_BOUND_ARTIFACT_NOT_AUTHENTICATED", "group657_closed": False})})
    files["adaptation.patch"] = "".join(difflib.unified_diff(
        base434.splitlines(True), unbound.splitlines(True),
        fromfile="Group434-reviewed65e8.py", tofile="Group657-unbound.py")).encode()
    files["binding.patch"] = "".join(difflib.unified_diff(
        unbound.splitlines(True), reader.splitlines(True),
        fromfile="Group657-unbound.py", tofile="Group657-actual-run.py")).encode()
    files["recovery-checks.json"] = dump(checks)
    report = {"schema": "e107-group657-exact-reader-recovery-v1", "session": recipe["session"],
              "status": "RECOVERED_EXACT_READER_ACTUAL_ARTIFACT_PENDING", "reader": fp(reader.encode()),
              "checks": len(checks), "failed_checks": sum(not row["passed"] for row in checks),
              "original_scratch_reader_recovered_exactly": True, "original_scratch_preparation_receipt_lost": True,
              "new_lean_execution": False, "new_lint_execution": False, "actual_artifact_authenticated": False,
              "group657_closed": False, "root_problem_proved": False,
              "all_990_canonical_leaves_proved": False, "publication_performed": False}
    files["recovery.json"] = dump(report)
    files["SHA256SUMS"] = "".join(hashlib.sha256(data).hexdigest() + "  " + name + "\n"
                                for name, data in sorted(files.items())).encode()
    for name, data in files.items():
        target = args.output / name
        if target.is_symlink() or (target.exists() and target.read_bytes() != data):
            raise ValueError("Refusing to overwrite different recovery output: " + name)
    for name, data in files.items():
        target = args.output / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    print(json.dumps({**report, "files_written": len(files)}, sort_keys=True))

if __name__ == "__main__":
    main()
