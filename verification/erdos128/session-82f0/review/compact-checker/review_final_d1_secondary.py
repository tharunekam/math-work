#!/usr/bin/env python3
"""Bounded secondary receipt review; no extraction or compiled-object reread."""
import hashlib
import json
import re
import subprocess
import zipfile
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parents[5]
FINAL = ROOT.parent / "upstream-audit-82f0/session-82f0/full-run-48927245556/final"
SOURCE = "7098ae7a2503e3ad94f5013b83c111c1f370e481"
ACTIVATION = "32d9304523068a7ce8befc6c5cf74dddf3ad68b6"
PLAN_SHA = "17a470e22c7c1a6b9166f6b745f5349c88bfe678a0bf3d1ebf3d8f1702cf4683"
REQUEST_SHA = "ccc00468269ee12698066104a8482ddabdc856d5dceb4a8398109bad89ffb38e"
GUARD_SHA = "402cacccfc863f5278b14977a5157e869cfe9277ad40282c981fb122a1875cbc"
ZIP_SHA = "da5aa80bd58b36a03c61708b924316b2a6905b1e2183724a3debdea086632709"
PRIMARY_SHA = "f4608603ad6eac04584ac04a43303ba350480ef6d0d80ced277c949b9680be55"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def binding(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def require(raw, expected):
    actual = binding(raw)
    assert all(actual[k] == expected[k] for k in actual)
    return actual


zip_path = FINAL / "receipt.zip"
assert zip_path.stat().st_size == 3255148
with zip_path.open("rb") as f:
    assert hashlib.file_digest(f, "sha256").hexdigest() == ZIP_SHA
metadata = json.loads((FINAL / "github-artifacts.json").read_bytes())
artifact = next(a for a in metadata["artifacts"] if a["id"] == 16600145787)
assert artifact["digest"] == "sha256:" + ZIP_SHA and artifact["size_in_bytes"] == 3255148
assert artifact["workflow_run"]["head_sha"] == ACTIVATION
job = next(j for j in json.loads((FINAL / "github-jobs.json").read_bytes())["jobs"] if j["id"] == 150503564273)
assert job["run_id"] == 48927245556 and job["status"] == "completed" and job["conclusion"] == "success"
primary_raw = (FINAL / "authenticated-receipt.json").read_bytes()
assert binding(primary_raw)["sha256"] == PRIMARY_SHA
primary = json.loads(primary_raw)
assert primary["status"] == "AUTHENTICATED_FULL_D1_DONOR_AND_FOUR_ROWS_PASS"

with zipfile.ZipFile(zip_path) as z:
    names = z.namelist()
    assert len(names) == len(set(names))
    assert all(not PurePosixPath(n).is_absolute() and ".." not in PurePosixPath(n).parts for n in names)
    plan_raw = z.read("proof/plan.json")
    request_raw = z.read("proof/request.json")
    verdict_raw = z.read("proof/verdict.json")
    plan, request, verdict = map(json.loads, [plan_raw, request_raw, verdict_raw])
    assert binding(plan_raw)["sha256"] == PLAN_SHA
    assert binding(request_raw)["sha256"] == REQUEST_SHA
    assert plan_raw == z.read("source-materialization/plan.json")
    assert plan_raw == (ROOT / "verification/erdos128/session-82f0/shards/full/plans/full-d1.json").read_bytes()
    assert request_raw == (ROOT / plan["assembly"]["request"]["path"]).read_bytes()
    require(plan_raw, verdict["plan"])
    require(request_raw, verdict["request"])
    assert plan["source_commit"] == request["source_commit"] == verdict["source_commit"] == SOURCE
    assert plan["source_tree"] == request["source_tree"] == "8b502ce5223ee1b289d637bf495dc88589c251d4"
    assert verdict["status"] == "passed" and verdict["full_donor_asserted"] and verdict["whole_domain_binding"]
    assert verdict["registered_stock_verdict"] is None
    identity = verdict["identity"]
    assert identity["control_commit"] == ACTIVATION and identity["run_id"] == "48927245556"
    imports = json.loads(z.read("proof/import-authentication.json"))
    assert imports == verdict["imports"]
    assert imports["identity"] == identity
    expected_cells = [f"baseline:{i}" for i in range(1694)]
    assert plan["expected_cell_ids"] == imports["cell_ids"] == expected_cells
    assert len(plan["shards"]) == len(imports["shards"]) == 16
    all_cells = []
    shard_rows = []
    for shard in plan["shards"]:
        sid = shard["id"]
        bundle_raw = z.read(f"imported-bundles/{sid}.json")
        bundle = json.loads(bundle_raw)
        recorded = next(s for s in imports["shards"] if s["shard_id"] == sid)
        require(bundle_raw, recorded["bundle"])
        assert bundle["shard_id"] == sid and bundle["identity"] == identity
        assert bundle["cell_ids"] == recorded["cell_ids"] == shard["cell_ids"]
        assert bundle["plan"] == binding(plan_raw)
        assert set(o["module"] for o in bundle["objects"]) == set(shard["exports"])
        all_cells.extend(bundle["cell_ids"])
        shard_rows.append({"id": sid, "leaf_count": len(bundle["cell_ids"]), "bundle": binding(bundle_raw)})
    assert len(all_cells) == len(set(all_cells)) == 1694 and set(all_cells) == set(expected_cells)
    imported_names = [o["module"] for o in imports["objects"]]
    assert len(imported_names) == len(set(imported_names)) == 1707
    assert imported_names == plan["assembly"]["imported_modules"]
    module_names = [m["module"] for m in request["modules"]]
    assert module_names == plan["assembly"]["new_modules"] and len(module_names) == 58
    groups = [n for n in module_names if ".Branches.Group" in n]
    assert groups == [f"E128Session82f0.FullExplicit.Baseline.Branches.Group{i:03d}" for i in range(55)]
    materialization = json.loads(z.read("source-materialization/materialization.json"))
    assert materialization["derived_commit"] == SOURCE
    assert materialization["derived_tree"] == plan["source_tree"]
    assert verdict["source_materialization"]["verified_source_members"] == 1750

    guard = z.read("proof/objects/E128Expected82f0.lean")
    assert guard == request["contract"]["content"].encode()
    require(guard, verdict["contract"])
    assert binding(guard)["sha256"] == GUARD_SHA
    assert b"theorem exact_type :" in guard
    assert b"theorem original_sparse_type : W9061604VegaDonors.SparseOn true" in guard
    assert b"(k : Fin 13) (hk : k = 2" in guard
    assert "(target :" not in guard.decode() and "(hdonor :" not in guard.decode()
    # The three final assembly/transfer sources, not the 1,694 leaf objects.
    final_source_bindings = []
    for entry in request["modules"]:
        if entry["module"] not in {module_names[0], module_names[-2], module_names[-1]}:
            continue
        recorded = next(s for s in verdict["sources"] if s["path"] == entry["path"])
        raw = z.read("proof/" + recorded["snapshot"])
        require(raw, entry)
        assert raw == subprocess.check_output(["git", "show", SOURCE + ":" + entry["path"]], cwd=ROOT)
        final_source_bindings.append({"module": entry["module"], "path": entry["path"], **binding(raw)})

    all_modules = module_names + [request["contract"]["module"]]
    stages = verdict["stages"]
    expected_stages = [(kind, name) for name in all_modules for kind in ["strict_compile", "fresh_kernel"]]
    assert [(s["kind"], s["module"]) for s in stages] == expected_stages and len(stages) == 118
    commands = json.loads(z.read("proof/commands.json"))
    runtime_raw = z.read("proof/runtime.json")
    runtime = json.loads(runtime_raw)
    require(runtime_raw, verdict["runtime"])
    assert runtime["pins"] == plan["pins"] == request["pins"]
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in runtime["compiler_version"]
    assert request["compile_timeout_seconds"] == request["kernel_timeout_seconds"] == 1800
    timings = []
    # Inspect all final gate command metadata; primary auth owns full raw/object authentication.
    for stage in stages:
        command = commands[stage["command_index"]]
        stem = stage["module"].replace(".", "/")
        if stage["kind"] == "strict_compile":
            expected = [runtime["compiler"], "-j1", "-DElab.async=false", "-DwarningAsError=true", "-o", stem + ".olean", stem + ".lean"]
        else:
            expected = [runtime["checker"], "--verbose", stage["module"]]
        assert command["command"] == expected and command["exit_code"] == stage["exit"] == 0
        assert not command.get("timed_out") and not command.get("launch_error")
        assert command["timeout_seconds"] == 1800
        assert command["cwd"] == "/home/runner/work/math-work/math-work/e128-final-proof/objects"
        timings.append({"module": stage["module"], "kind": stage["kind"], "seconds": command["seconds"]})
    targets = request["theorems"] + ["E128Expected82f0.exact_type"]
    assert len(targets) == len(set(targets)) == 6
    audit_command = next(c for c in commands if c["label"] == "named-axioms")
    assert audit_command["exit_code"] == 0 and not audit_command.get("timed_out")
    assert audit_command["command"] == [runtime["compiler"], "-j1", "-DElab.async=false", "-DwarningAsError=true", "E128AxiomAudit82f0.lean"]
    stdout = z.read("proof/" + audit_command["stdout"]["path"])
    stderr = z.read("proof/" + audit_command["stderr"]["path"])
    require(stdout, audit_command["stdout"])
    require(stderr, audit_command["stderr"])
    assert not re.search(rb"\b(?:error|warning):|sorryAx", stdout + stderr)
    axioms = {}
    for name in targets:
        match = re.search("'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", stdout.decode())
        assert match
        actual = {s.strip() for s in match.group(1).split(",") if s.strip()}
        assert actual == STANDARD
        axioms[name] = sorted(actual)
    assert axioms == verdict["named_axioms"] == primary["final_named_axioms"]
    total_pairs = sum(len(s["exports"]) + 1 for s in plan["shards"]) + len(all_modules)
    total_audits = sum(3 * len(s["cell_ids"]) + 3 for s in plan["shards"]) + len(targets)
    assert total_pairs == primary["total_compile_and_kernel_pairs"] == 1977
    assert total_audits == primary["total_named_axiom_targets"] == 5136
    report = {
        "kind": "INDEPENDENT_BOUNDED_SECONDARY_FULL_D1_RECEIPT_REVIEW",
        "session_id": "sess-20261211-2255-82f0",
        "status": "SECONDARY_BOUNDARY_COVERAGE_FINAL_GATES_AND_AXIOMS_PASS",
        "run_id": 48927245556, "job_id": 150503564273,
        "activation": ACTIVATION, "source_commit": SOURCE, "source_tree": plan["source_tree"],
        "receipt_artifact": {"id": 16600145787, "bytes": 3255148, "sha256": ZIP_SHA},
        "plan": binding(plan_raw), "request": binding(request_raw), "literal_guard": binding(guard),
        "original_verdict": binding(verdict_raw), "primary_authenticated_receipt": binding(primary_raw),
        "primary_status": primary["status"],
        "coverage": {"disjoint_shards": 16, "exact_leaf_count": 1694, "imported_modules": 1707,
                     "new_source_modules": 58, "branch_groups": 55, "final_strict_kernel_pairs": 59,
                     "total_strict_kernel_pairs_including_shards": total_pairs,
                     "final_named_axiom_targets": 6, "total_named_axiom_targets_including_shards": total_audits},
        "shards": shard_rows, "selected_final_source_bindings": final_source_bindings,
        "named_axioms": axioms, "original_named_axiom_stdout": binding(stdout),
        "final_compile_seconds_sum": sum(t["seconds"] for t in timings if t["kind"] == "strict_compile"),
        "final_kernel_seconds_sum": sum(t["seconds"] for t in timings if t["kind"] == "fresh_kernel"),
        "scope": {
            "donor": "Original W9061604VegaDonors.SparseOn true (ImageRegion (3 : Fin4)), represented on Fin14 with the original occupied-zero condition. Coordinate nonnegativity, mass1, every independent Boolean-set mass<=2/5, and the original selected heavy mass>1/2 are preserved. The result gives a bounded half of mass1/2 with original ordered donor energy<=1/25.",
            "four_rows": "Original16-vertex graph, k:Fin13 with k=2 or3 or5 or6, coordinate nonnegativity, mass1, original strict independent-set mass<2/5, original core heavy mass>1/2 and the chosen active positive-support condition. Conclusion is the original mask/pivot/choose energy<=1/25 form.",
            "no_assumed_core_certificate_branch_or_donor": True,
            "no_registered_target_or_stock_acceptance": True,
            "original_contributor_credits": "W9061604 donor/certificate work, W160 support/fiber lift, W17 rounding, original Vega graph contributors; exact source bytes are preserved."
        },
        "method": "Stream-read only the already shared small receipt ZIP. Compare exact plan/request/guard, bundle coverage metadata, three final source snapshots against immutable Git, all59 strict/kernel command pairs and six raw named-axiom outputs. No extraction, object-ZIP access, compiled-object reread, download, Lean execution, primary authenticator rerun or source/control mutation.",
        "limits": "Primary object-byte and all original raw-stream authentication belongs to the separately pinned f4608603 primary receipt. This secondary review is additional consistency evidence; durable archival/readback belongs to the coordinator. Registered stock verdict remains null.",
        "registered_stock_verdict": None, "object_bytes_reaudited": 0, "zip_extraction_performed": False
    }
print(json.dumps(report, indent=2, sort_keys=True))
