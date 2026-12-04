#!/usr/bin/env python3
"""Bounded offline checker comparison and already-fetched receipt binding."""
import base64
from datetime import datetime, timezone
from hashlib import sha1, sha256
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
GIT = ["git", "--no-lazy-fetch", "--git-dir=" + str(ROOT / "resume-w10/oma.git")]
LOCAL = "f821b6aec5d23c700cd82c18e23908f4a8f1167e"
ACCEPTED = "758745870260c8ad771ed6e84ecd581d6f545290"
RECEIPT_CHECKER = "45583739b5a48476aafa12295eb4ffdca4394523"


def load(path):
    return json.loads(Path(path).read_text())


def save(name, record):
    (HERE / name).write_text(json.dumps(record, indent=2) + "\n")


def blob_of_bytes(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def ls_entry(ref, path):
    r = subprocess.run(GIT + ["ls-tree", ref, "--", path], capture_output=True, text=True, timeout=10)
    assert r.returncode == 0, r.stderr
    rows = r.stdout.splitlines()
    assert len(rows) == 1, (ref, path, rows)
    fields = rows[0].split(None, 3)
    return {"type":fields[1], "oid":fields[2], "path":fields[3]}


def main():
    receipt = load(HERE / "w09-official-receipt.json")
    verdict_raw = (HERE / "w09-official-verdict.json").read_bytes()
    verdict = json.loads(verdict_raw)
    log_raw = (HERE / "w09-official-checker-job.log").read_bytes()
    log = log_raw.decode()
    workflow = load(HERE / "w09-workflow-run.json")
    acquisition = load(HERE / "acquisition.json")
    checks = []
    for item in acquisition["retrievals"]:
        if item["git_blob"]:
            assert blob_of_bytes((HERE / item["local_file"]).read_bytes()) == item["git_blob"]
    checks.append("Saved receipt, raw verdict and job-log bytes match their immutable Git blob IDs.")
    assert sha256(verdict_raw).hexdigest() == receipt["result"]["raw_verdict_sha256"]
    assert sha256(log_raw).hexdigest() == receipt["result"]["job_log_sha256"]
    checks.append("Raw verdict and saved job-log SHA-256 hashes match the binding receipt.")
    encoded = re.findall(r"^\d{4}-\d\d-\d\dT\S+Z RESULT_VERDICT_BASE64:([A-Za-z0-9+/=]+)$", log, re.M)
    assert len(encoded) == 1 and base64.b64decode(encoded[0], validate=True) == verdict_raw
    checks.append("Exactly one actual timestamped base64 verdict record decodes byte-for-byte to the saved raw verdict.")
    assert receipt["problem"] == verdict["problem"] == "mo-503885"
    assert receipt["proof"]["file"] == verdict["file"] == "proofs/mo-503885.lean"
    assert receipt["proof"]["target"] == verdict["target"] == "type_of% @OMA.S_mo_503885.main"
    assert receipt["proof"]["declaration"] == verdict["decl"] == "OMA.S_mo_503885.main"
    assert verdict["verdict"] == "accepted" and verdict["ok"] is True and not verdict["errors"]
    assert verdict["reason"] == "kernel accepted; axioms within propext, Classical.choice, Quot.sound"
    checks.append("Target, declaration, proof path, prerequisite and accepted raw verdict belong specifically to MO503885.")
    assert workflow["id"] == receipt["run"]["id"] == 47234258189
    assert workflow["head_sha"] == receipt["run"]["workflow_commit"] == "d8f81c5124cccdac3a86e97250cb9a4eaec3e429"
    assert workflow["conclusion"] == receipt["run"]["conclusion"] == "success"
    assert workflow["status"] == "completed"
    assert workflow["path"] == ".github/workflows/mo503885-current-check.yml"
    checks.append("Already-fetched Actions metadata confirms the receipt's run ID, workflow commit, completed state and success.")
    env_bindings = {"SOURCE_COMMIT":receipt["source_archive"]["commit"],
                    "CHECKER_COMMIT":RECEIPT_CHECKER,
                    "FC_COMMIT":receipt["environment"]["formal_conjectures_commit"],
                    "MATHLIB_COMMIT":receipt["environment"]["mathlib_commit"],
                    "PROOF_SHA256":receipt["proof"]["sha256"],
                    "STATEMENT_SHA256":receipt["prerequisite"]["sha256"]}
    for key, value in env_bindings.items():
        observed = set(re.findall(r"^\d{4}-\d\d-\d\dT\S+Z\s+" + key + r": ([a-f0-9]+)$", log, re.M))
        assert observed == {value}, (key, observed)
    assert receipt["checker"]["commit"] == RECEIPT_CHECKER
    assert 'bash tools/check.sh "$PROOF" "$results/verdict.json"' in log
    assert log.count("proofs/mo-503885.lean: OK") >= 3
    assert log.count("statements/mo-503885.lean: OK") >= 3
    assert 'test "$checker_rc" -eq 0' in log
    checks.append("The successful job pins proof/checker/runtime identities, verifies proof/statement hashes before and after, and invokes the official tools/check.sh.")
    for tree_name in ("tools", "data"):
        tree = receipt["checker"][tree_name+"_tree"]
        assert ls_entry(LOCAL, tree_name)["oid"] == tree
        assert 'test "$(git -C checker rev-parse HEAD:' + tree_name + ')" = ' + tree in log
    checks.append("The successful job explicitly asserts the same full tools and data tree IDs present in the earlier local canonical snapshot.")
    old = load(ROOT / "resume-w10/prior-input-equivalence.json")
    assert old["checker_receipt_commit"] == ACCEPTED
    comparisons = []
    for item in old["input_comparison"]:
        path = item["path"]
        local_blob = ls_entry(LOCAL, path)["oid"]
        assert local_blob == item["fresh_checker_blob"]
        checker_blob = None
        basis = None
        if path.startswith("tools/") or path.startswith("data/"):
            directory, leaf = path.split("/", 1)
            checker_blob = ls_entry(receipt["checker"][directory+"_tree"], leaf)["oid"]
            basis = "Locally present full tree, explicitly asserted by the successful pinned checker job"
        elif path == receipt["prerequisite"]["file"]:
            checker_blob = receipt["prerequisite"]["git_blob"]
            assert receipt["prerequisite"]["sha256"] == item["fresh_checker_sha256"]
            basis = "Exact statement blob/hash asserted in the successful pinned checker job"
        comparisons.append({"path":path, "old_accepted_blob":item["fresh_checker_blob"],
                            "old_accepted_sha256":item["fresh_checker_sha256"],
                            "local_snapshot_blob":local_blob, "receipt_checker_blob":checker_blob,
                            "receipt_checker_matches":None if checker_blob is None else checker_blob==item["fresh_checker_blob"],
                            "basis":basis or "Not read at receipt checker pin before shared network backoff"})
    assert sum(row["receipt_checker_matches"] is True for row in comparisons) == 12
    assert sum(row["receipt_checker_matches"] is None for row in comparisons) == 1
    assert not any(row["receipt_checker_matches"] is False for row in comparisons)
    proof = (ROOT / "resume-w10/proof.lean").read_bytes()
    assert sha256(proof).hexdigest() == "dfdf39d49e22a936c9b4cda659e7948264adf2db64ada12f69cb31aaca06c69c"
    assert blob_of_bytes(proof) == "27be221169753ea9af86f3c5033851d19e3ec38a"
    assert ls_entry("67a0d8a2ad041598284671e9e815b16821185c24", "proofs/mo-341854.lean")["oid"] == blob_of_bytes(proof)
    assert receipt["environment"]["formal_conjectures_commit"] == old["runtime_metadata"]["formal_conjectures_commit"]
    assert receipt["environment"]["formal_conjectures_manifest_sha256"] == old["runtime_metadata"]["lake_manifest_sha256"]
    binding = {"status":"SAVED_W09_OFFICIAL_RECEIPT_BINDING_VERIFIED", "checked_at_utc":datetime.now(timezone.utc).isoformat(),
               "checks":checks, "checks_passed":len(checks), "problem":"mo-503885",
               "checker_commit":RECEIPT_CHECKER, "workflow_run":workflow["html_url"],
               "workflow_commit":workflow["head_sha"],
               "proof_sha256":receipt["proof"]["sha256"],
               "raw_verdict_sha256":sha256(verdict_raw).hexdigest(), "job_log_sha256":sha256(log_raw).hexdigest(),
               "proof_checker_run_binding_consistent":True,
               "limitations":["The workflow YAML and Actions artifact archive were not fetched before backoff; the declared workflow file hash is not independently recomputed.",
                              "The saved log is authenticated to its immutable math-work blob and binding receipt; it was not separately redownloaded from the Actions log endpoint in this audit.",
                              "No new acceptance for MO341854 is inferred from MO503885's acceptance."]}
    save("w09-binding-audit.json", binding)
    result = {"status":"NO_DEMONSTRATED_DRIFT_IN_AVAILABLE_INPUTS_ONE_TARGET_STATEMENT_PENDING",
              "checked_at_utc":datetime.now(timezone.utc).isoformat(),
              "old_accepted_checker":ACCEPTED,"local_canonical_snapshot":LOCAL,
              "receipt_checker_pin":RECEIPT_CHECKER,"live_main_rechecked":False,
              "old_receipt_input_count":13,"same_at_receipt_pin":12,"different_at_receipt_pin":0,
              "unknown_at_receipt_pin":["statements/mo-341854.lean"],
              "all_13_match_at_local_snapshot":True,
              "tools_tree_identical":True,"data_tree_identical":True,
              "runtime_metadata_same":True,"comparisons":comparisons,
              "mo341854_proof":{"observed_submission_head":"67a0d8a2ad041598284671e9e815b16821185c24",
                               "sha256":sha256(proof).hexdigest(),"git_blob":blob_of_bytes(proof),"bytes":len(proof)},
              "fresh_mo341854_check_performed":False,"fresh_mo341854_acceptance_claimed":False,
              "fresh_check_required_for_demonstrated_drift":False,
              "fresh_check_requirement_fully_resolved":False,
              "recommendation":"After the shared gate reopens and is refreshed, perform one shallow canonical fetch and confirm the target statement plus all consumed inputs at that exact head. If unchanged, the prior receipt still has byte-equivalence support; if a consumed input changed, run unmodified official tools/check.sh for the same MO341854 proof on that pinned checker.",
              "network_gate_until_at_least_utc":"2026-12-04T01:05:00Z",
              "no_network_after_gate_notice":True,"new_hosted_workflow_launched":False,
              "ownership_or_publication_mutation":False}
    save("mo341854-input-audit.json", result)
    print(json.dumps({"binding":binding["status"],"binding_checks":len(checks),
                      "same":12,"different":0,"unknown":result["unknown_at_receipt_pin"],
                      "network_access_paused":True}))


if __name__ == "__main__":
    main()
