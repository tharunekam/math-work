#!/usr/bin/env python3
"""Pin an independently reviewed, author-frozen candidate closure.

This prepares source manifests only. It never runs Lean or publishes files.
The candidate commit is supplied by the coordinating agent after remote
readback. Every compiled source has an explicit repository-path mapping;
later manifests, tools, and receipts are not attributed to that commit.
"""

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess


ROOT = Path(__file__).resolve().parents[1]


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def bind(path):
    data = path.read_bytes()
    return {"path": str(path.relative_to(ROOT)), "bytes": len(data),
            "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--candidate-commit", required=True)
    parser.add_argument("--repository-checkout", type=Path, default=ROOT.parent / "math-work-session-7a76",
                        help="Read-only Git checkout containing the exact coordinating source commit")
    args = parser.parse_args()
    require(re.fullmatch(r"[0-9a-f]{40}", args.candidate_commit), "Invalid remote candidate commit")
    source_manifest = ROOT / "harness/source-manifest.json"
    require(not source_manifest.exists(), "Refusing to replace an already frozen source manifest")
    metadata = json.loads((ROOT / "review/original-input.json").read_text())
    static = json.loads((ROOT / "review/static-review.json").read_text())
    row = metadata["row"]
    index, width, position = row["index"], row["base"], row["original_index"]
    require(ROOT.name == f"row{index}", "Wrong row root")
    require(static["status"] == "STATIC_REVIEW_PASSED_KERNEL_GATES_PENDING", "Static review has not passed")
    require(static["candidate_commit"] == args.candidate_commit, "Static review not bound to supplied remote commit")
    require(metadata["claim_commit"] == static["claim_commit"], "Claim binding changed")
    sources = []
    remote_prefix = "verification/erdos1052/session-7a76/rows643-646"
    def remote_bytes(path):
        result = subprocess.run(["git", "show", args.candidate_commit + ":" + path],
                                cwd=args.repository_checkout, capture_output=True, check=False)
        require(result.returncode == 0, f"Cannot read exact source commit path: {path}")
        return result.stdout
    for role, entries in [("dependency", static["frozen_dependencies"]),
                          ("candidate", static["candidate_sources"]),
                          ("independent_contract", static["review_sources"][:1])]:
        for expected in entries:
            actual = bind(ROOT / expected["path"])
            require(actual == expected, f"Reviewed source changed: {expected['path']}")
            if role == "candidate":
                remote_path = actual["path"]
            elif role == "dependency":
                remote_path = remote_prefix + "/inputs/" + Path(actual["path"]).name
            else:
                remote_path = remote_prefix + f"/row{index}/" + actual["path"]
            require(remote_bytes(remote_path) == (ROOT / actual["path"]).read_bytes(),
                    f"Immutable Git source differs from reviewed source: {remote_path}")
            sources.append({"module": actual["path"][:-5].replace("/", "."), "role": role,
                            "repository": "tharunekam/math-work", "repository_path": remote_path,
                            "source_commit": args.candidate_commit, **actual})
    targets = []
    for namespace, path in [("H3ResidualF2f3", "lemmas/H3ResidualF2f3/Composition.lean"),
                            ("H3SegmentedF2f3", "lemmas/H3SegmentedF2f3/Adapter.lean")]:
        targets.extend(namespace + "." + name for name in re.findall(r"^theorem ([A-Za-z_0-9]+)", (ROOT / path).read_text(), re.M))
    row_namespace = f"E1052Session7a76.Row{index}"
    targets += [row_namespace + "." + name for name in ["initial", "cutoff_exact"]
                + [f"segment{i:02}" for i in range(static["segment_count"])]
                + ["residual_closed", "position", "accepted", "closed"]]
    targets += static.get("additional_axiom_targets", [])
    targets += [row_namespace + "Review." + name for name in ["position_exact", "accepted_exact", "closed_exact"]]
    original = bind(ROOT / static["original_source"]["path"])
    require(original == static["original_source"], "Original target input changed")
    original_snapshot_path = remote_prefix + f"/row{index}/" + original["path"]
    require(remote_bytes(original_snapshot_path) == (ROOT / original["path"]).read_bytes(),
            "Original target snapshot differs from immutable Git source")
    original = {**original, "repository": "tharunekam/math-work", "repository_path": row["path"],
                "source_commit": metadata["original_source_commit"],
                "snapshot_repository_path": original_snapshot_path, "snapshot_commit": args.candidate_commit}
    manifest = {
        "schema_version": 1, "session_id": metadata["session_id"], "claim_commit": metadata["claim_commit"],
        "source_commit": args.candidate_commit,
        "source_commit_scope": "All compiled proof sources, including unchanged dependencies and the independently authored literal contract, at the explicit repository paths attached to each source. This manifest, later review reruns, helper tools, and verification receipts are not asserted present in that commit.",
        "original_source_commit": metadata["original_source_commit"],
        "scope": f"Original E1052 H3 packet row {index} only: index {position}, width {width}, unchanged position/accepted/closed theorem triple. No whole-H3, stock-checker, publication, or merge verdict.",
        "contract_module": f"review.Row{index}Contract", "sources": sources, "inputs": [original], "axiom_targets": targets,
    }
    spec = importlib.util.spec_from_file_location("frozen_runner", ROOT / "harness/verify.py")
    runner = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(runner)
    require(bind(ROOT / "harness/verify.py")["sha256"] == static["runner_sha256"], "Reviewed runner changed")
    runner.validate_manifest(manifest)
    runner.check_sources(ROOT, manifest)
    runner.write_json(source_manifest, manifest)
    origins = {
        "schema_version": 1, "source_manifest_sha256": runner.file_digest(source_manifest),
        "candidate_source_commit": args.candidate_commit, "candidate_modules": [source for source in sources if source["role"] == "candidate"],
        "dependencies": [source for source in sources if source["role"] == "dependency"],
        "original_target_source_commit": metadata["original_source_commit"], "original_target": original,
        "independent_contract": [source for source in sources if source["role"] == "independent_contract"][0],
        "independent_contract_origin": "Independently authored literal contract, frozen before canonical verification and archived in candidate_source_commit at its explicit repository_path.",
        "later_artifacts_not_claimed_in_candidate_commit": ["harness/source-manifest.json", "harness/source-origins.json",
            "harness/freeze_manifest.py", "harness/verify.py", "review/static-review.json rerun with immutable commit", "evidence/run-001"],
    }
    runner.write_json(ROOT / "harness/source-origins.json", origins)
    print(json.dumps({"row": index, "manifest": str(source_manifest), "sha256": runner.file_digest(source_manifest),
                      "modules": len(sources), "axiom_targets": len(targets), "expected_commands": 3 + 2 * len(sources)}, indent=2))


if __name__ == "__main__":
    main()
