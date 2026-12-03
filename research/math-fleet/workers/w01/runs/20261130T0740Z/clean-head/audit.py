#!/usr/bin/env python3
"""Authenticate the two actual clean-head check artifacts from run46377365420.

This offline audit requires the downloaded real artifacts and API receipts.
It does not execute Lean, rerun witness computations or mutate a repository.
"""
from pathlib import Path
import hashlib
import io
import json
import re
import zipfile

ROOT = Path(__file__).resolve().parent
RUN = 46377365420
SUPPORT_HEAD = "2ba6683aebd81582744e2661d31dcabba4070193"
SUPPORT_TREE = "2122e03ea8114f13687b6373d3f881740db22054"
BASE = "7ebd31f312e008e4ab3c633acc6b36d22688cd82"
CANDIDATES = {
    "oeis-a276825.R1.H1": ("16df41548b5241cecba4692285280ae25ff8825b", 141707938858),
    "oeis-a387940.R1.H1": ("c8e1b5557cb93e20fa0bf603a8346e275356be5f", 141707939173),
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def read_json(relative):
    return json.loads((ROOT / relative).read_text())


def fingerprint(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def core(identity):
    return {key: identity[key] for key in ("bytes", "sha256", "git_blob")}


def main():
    run, jobs, metadata = map(read_json, ("run.json", "jobs.json", "metadata.json"))
    assert run["id"] == RUN and run["head_sha"] == SUPPORT_HEAD and run["event"] == "push"
    assert run["status"] == "completed" and run["conclusion"] == "success"
    job_map = {job["id"]: job for job in jobs["jobs"]}
    assert set(job_map) == {job for _, job in CANDIDATES.values()}
    assert all(job["status"] == "completed" and job["conclusion"] == "success" for job in job_map.values())
    support_commit = read_json("support-commit.json")
    assert support_commit["sha"] == SUPPORT_HEAD and support_commit["tree"]["sha"] == SUPPORT_TREE
    support = read_json("support-source-bindings.json")
    base_sources = read_json("base-source-bindings.json")
    for bindings, directory, key, value in [(support, "support", "head", SUPPORT_HEAD), (base_sources, "base", "ref", BASE)]:
        for path, binding in bindings.items():
            assert binding[key] == value
            assert fingerprint((ROOT / "immutable" / directory / path).read_bytes()) == core(binding)
    reviewed = read_json("PRE_EXECUTION_REVIEW.json")
    assert reviewed["decision"] == "PASS_STATIC_EXACT_FROZEN_EXECUTION_PACKET"
    for path, identity in reviewed["frozen_files"].items():
        assert identity == core(support[path])
    manifest_path = "research/continuation-proof-review/clean/inputs.json"
    manifest = read_json("immutable/support/" + manifest_path)
    assert set(manifest["proofs"]) == set(CANDIDATES)
    assert manifest["repository"] == "tharunekam/open-math-agents"
    candidate_api = {entry["head"]: entry for entry in read_json("CANDIDATE_API_EVIDENCE.json")}
    catalog_tree = read_json("CATALOG_TREE_EVIDENCE.json")
    assert catalog_tree["base_ref"] == BASE
    catalog_entry = next(e for e in catalog_tree["data_tree"]["tree"] if e["path"] == "catalog.json")
    assert catalog_entry["sha"] == "dfdf3b5d704e110e83e6559721093cfcd7b338d3" and catalog_entry["size"] == 3584589
    artifact_map = {a["name"]: a for a in metadata["artifacts"]}
    assert set(artifact_map) == {"clean-finite-" + target for target in CANDIDATES}
    reviewed_targets = {}
    for target, (candidate, job_id) in CANDIDATES.items():
        expected = manifest["proofs"][target]
        assert expected["candidate_head"] == candidate and expected["base_head"] == BASE
        evidence = candidate_api[candidate]
        assert evidence["parents"] == [BASE]
        assert evidence["comparison"]["files"] == [{"filename": expected["file"], "status": "added", "sha": expected["proof"]["git_blob"]}]
        assert evidence["comparison"]["total_commits"] == 1 and evidence["comparison"]["ahead_by"] == 1 and evidence["comparison"]["behind_by"] == 0
        job = job_map[job_id]
        assert job["run_id"] == RUN and job["name"] == "finite (" + target + ")"
        meta = artifact_map["clean-finite-" + target]
        assert meta["workflow_run"]["id"] == RUN and meta["workflow_run"]["head_sha"] == SUPPORT_HEAD
        zip_raw = (ROOT / target / "actual-artifact.zip").read_bytes()
        zip_identity = fingerprint(zip_raw)
        assert len(zip_raw) == meta["size_in_bytes"] and "sha256:" + zip_identity["sha256"] == meta["digest"]
        expected_members = {"checker.log", "inputs.json", "lean-version.txt", target + ".lean", "result.json", "verdict.json"}
        members = {}
        with zipfile.ZipFile(io.BytesIO(zip_raw)) as archive:
            assert len(archive.namelist()) == len(expected_members) and set(archive.namelist()) == expected_members
            for name in expected_members:
                raw = archive.read(name)
                assert raw == (ROOT / target / "artifact" / name).read_bytes()
                members[name] = fingerprint(raw)
        result = read_json(target + "/artifact/result.json")
        verdict = read_json(target + "/artifact/verdict.json")
        assert result["repository"] == "tharunekam/open-math-agents" and result["problem"] == target
        assert result["run_id"] == str(RUN) and result["workflow_head"] == SUPPORT_HEAD
        assert result["candidate_head"] == result["checker_revision"] == candidate
        assert result["candidate_base"] == BASE and result["candidate_parents"] == [BASE]
        assert result["added_paths"] == [expected["file"]]
        assert result["proof_copied_into_candidate"] is False and result["source_mutated"] is False
        assert result["inputs_verified"] is True and result["checker_accepted"] is True
        assert result["normal_pr_acceptance"] is False and result["parent_conjecture_proved"] is False
        assert result["target_claim_or_lease_created"] is False
        assert core(result["proof"]) == members[target + ".lean"] == expected["proof"] and result["proof"]["mode"] == "100644"
        for receipt_key, path in [("runner", "research/continuation-proof-review/run_clean_finite.py"), ("manifest", manifest_path), ("runtime_setup", "research/continuation-proof-review/setup_runtime.sh")]:
            assert core(result[receipt_key]) == core(support[path]) and result[receipt_key]["mode"] in {"100644", "100755"}
        assert members["inputs.json"] == core(support[manifest_path])
        assert json.loads((ROOT / target / "artifact/inputs.json").read_text()) == manifest
        assert result["exit_code"] == 0 and result["command"] == ["bash", "tools/check.sh", expected["file"], "/mnt/oma/clean-finite-result/verdict.json"]
        assert result["checker_log"] == members["checker.log"] and result["verdict"] == members["verdict.json"]
        assert result["actual_verdict"] == verdict
        assert verdict["ok"] is True and verdict["verdict"] == "accepted" and verdict["errors"] == []
        assert verdict["type"] == "step" and verdict["theorem"] == "OMA.solution"
        assert verdict["file"] == expected["file"] and verdict["target"] == expected["target"]
        assert verdict["imports"] == expected["import"] and verdict["problem"] == target
        log = verdict["log"]
        full = re.findall(r"^'OMA\.solution' depends on axioms: \[([^\]]*)\][ \t]*$", log, re.M)
        empty = re.findall(r"^'OMA\.solution' does not depend on any axioms[ \t]*$", log, re.M)
        assert len(full) + len(empty) == 1
        axioms = [s.strip() for s in full[0].split(",") if s.strip()] if full else []
        assert set(axioms) <= ALLOWED and "sorryAx" not in log and sorted(set(axioms)) == result["axioms"]
        assert not re.search(r"(?:^|:)\d+:\d+: error", log, re.M)
        expected_source_paths = {"tools/check.sh", "tools/lint.py", expected["reduction_path"], expected["statement_path"], "data/catalog.json"}
        assert set(result["source_inputs"]) == expected_source_paths
        for path in expected_source_paths - {"data/catalog.json"}:
            assert core(result["source_inputs"][path]) == core(base_sources[path])
        for kind in ("reduction", "statement"):
            assert expected[kind] == core(base_sources[expected[kind + "_path"]])
        catalog = result["source_inputs"]["data/catalog.json"]
        assert catalog["git_blob"] == catalog_entry["sha"] and catalog["bytes"] == catalog_entry["size"] and catalog["mode"] == "100644"
        version = (ROOT / target / "artifact/lean-version.txt").read_text().strip()
        assert "version 4.33.1," in version and "commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
        job_log = (ROOT / target / "job.log").read_text()
        assert re.search(r"git log -1 --format=%H\n[^\n]* " + SUPPORT_HEAD + r"\n", job_log)
        assert re.search(r"git log -1 --format=%H\n[^\n]* " + candidate + r"\n", job_log)
        assert "SHA256 digest of uploaded artifact zip is " + zip_identity["sha256"] in job_log
        reviewed_targets[target] = {"candidate_head": candidate, "candidate_base": BASE, "candidate_tree": evidence["tree"], "job_id": job_id,
            "actual_artifact_id": meta["id"], "actual_zip": zip_identity, "actual_payloads": members,
            "actual_verdict": verdict, "actual_transitive_axioms": axioms, "actual_elapsed_seconds": result["elapsed_seconds"],
            "proof": expected["proof"], "source_inputs": result["source_inputs"], "checker_revision": result["checker_revision"],
            "actual_clean_head_checker_accepted": True, "normal_pr_acceptance": False, "parent_conjecture_proved": False,
            "scope": "For every integer 2 <= n <= 300, positive x and P with at most two prime factors counted with multiplicity satisfy x^3+P=n; P=1 is permitted. n=0,1 are vacuous. No n>300 assertion." if target.startswith("oeis-a276825") else "For every integer 1 <= n <= 300, an explicit squarefree semiprime k makes n^2+k a square. n=0 is vacuous; no minimum k or n>300 assertion.",
            "lean_version": version}
    report = {"schema": "independent-actual-clean-candidate-head-review-v1", "decision": "PASS_BOTH_ACTUAL_CLEAN_CANDIDATE_HEAD_CHECKS",
        "repository": "tharunekam/open-math-agents", "support_workflow_head": SUPPORT_HEAD, "support_workflow_tree": SUPPORT_TREE,
        "run_id": RUN, "run_conclusion": run["conclusion"], "candidates": reviewed_targets,
        "unchanged_checker_blob": "0863c4994bab16c572c45e96c10ce850144e9a47", "unchanged_linter_blob": "914bb07844255fbc60d56444be5cb9542ddf0823",
        "gate_scope": "This new run actually checked each clean candidate commit, independently from the support workflow checkout. Its result binds checker_revision to the candidate commit. Previous 29295/e76 research results were not relabeled or substituted.",
        "guard_and_kernel": "The unchanged checker compiled the exact committed proof with its root-qualified registered-target guard, then audited the actual transitive OMA.solution axioms. Real accepted verdict payloads, original exit 0 and exact named axiom reports were checked.",
        "mathematical_review_basis": "Exact proof bytes and canonical source definitions equal the previously independently reviewed finite certificates. This receipt authenticates actual source/CI evidence; it does not repeat arithmetic computation or run Lean locally.",
        "publication_gate": "Clears actual clean-head official precheck evidence for the original coordinator; root must use the live ownership/fence and original planner for subsequent transitions. This is not an ordinary main-bound PR verdict, and does not itself authorize a merge.",
        "normal_pr_acceptance": False, "parent_conjectures_proved": False, "local_lean_execution": False, "remote_mutations_by_this_review": False,
        "run_url": "https://github.com/tharunekam/open-math-agents/actions/runs/46377365420"}
    (ROOT / "INDEPENDENT_REVIEW.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"decision": report["decision"], "targets": {k: {f: v[f] for f in ("candidate_head", "actual_artifact_id", "actual_transitive_axioms", "actual_elapsed_seconds")} for k,v in reviewed_targets.items()},
                      "review_sha256": fingerprint((ROOT / "INDEPENDENT_REVIEW.json").read_bytes())["sha256"]}))


if __name__ == "__main__":
    main()
