#!/usr/bin/env python3
"""Generate exact row841 segment obligations; run only the authorized pilots.

Generation is not acceptance. Only independently compiled, kernel-replayed,
type-audited and axiom-audited pilot modules receive a proved receipt here.
The final chain and any full execution remain with the root session.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

SESSION = "sess-20261214-0600-9a73"
CLAIM = "fc7c7b9363f64bda86d0a2c7dda67f3f5114e437"
FRONTIER_SHA256 = "da55bf7859144a00f274f2f4a99508871ff1d549a50602904df2ab6082d128a4"
CHECKPOINTS_SHA256 = "85ba2b1f043188ffa3eb30c875f0826bc27c1c119a34a4b5e308ec5de8dadd8e"
BINDING_SHA256 = "dcb0e848078444632a247f45e5d259f45503c62393986a761cb2ddfce05b2348"
NUMERIC_SHA256 = "a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c"
NAMESPACE = "E1052Session9a73.Row841"
BASE_MODULE = "lemmas.E1052Session9a73.Row841"
PERMITTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PILOTS = {0, 60, 119}


def digest(path: Path) -> dict:
    data = path.read_bytes()
    return {"sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)}


def require(path: Path, expected: str) -> None:
    actual = digest(path)["sha256"]
    if actual != expected:
        raise RuntimeError(f"frozen input changed: {path}: {actual} != {expected}")


def dump(path: Path, data: object) -> None:
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")


def source_text(path: Path, text: str) -> None:
    if not path.exists() or path.read_text() != text:
        path.write_text(text)


def path_literal(path: list[list[int]] | None) -> str:
    if path is None:
        return "none"
    return "some [" + ",".join(f"({a},{b})" for a, b in path) + "]"


def create_sources(repo: Path, evidence: Path, row_dir: Path, out: Path) -> tuple[list[dict], dict]:
    frontier = repo / "lemmas/E1052Session9a73/Frontier.lean"
    points_path = evidence / "compact-paths.json"
    binding_path = evidence / "input-binding.json"
    numeric = repo.parent / "e1052-build/PureNumericDefault.lean"
    for path, expected in [(frontier, FRONTIER_SHA256), (points_path, CHECKPOINTS_SHA256),
                           (binding_path, BINDING_SHA256), (numeric, NUMERIC_SHA256)]:
        require(path, expected)
    binding = json.loads(binding_path.read_text())
    points = json.loads(points_path.read_text())["checkpoints"]
    assert len(points) == 121
    assert [p["actions"] for p in points] == [32 * i for i in range(120)] + [3837]
    assert points[0]["path"] == [] and points[-1]["path"] is None
    row = binding["row"]
    assert (row["mode"], row["base"], row["original_index"]) == ("sixHoles", 10321, 32)
    cell = row["certificate"]
    assert re.fullmatch(r"0x[0-9a-f]+", cell)
    row_dir.mkdir(parents=True, exist_ok=True)
    source = "import lemmas.E1052Session9a73.Frontier\n\n"
    source += "/- Exact original row841 constants. Session sess-20261214-0600-9a73.\n"
    source += "Paths are candidate data; each original segment is proved separately. -/\n\n"
    source += f"namespace {NAMESPACE}\n\n"
    source += f"def cell : Nat := {cell}\n"
    source += "def cut : Nat := 2 ^ (cell % 128)\n"
    source += "def initialCode : Nat := WitegNumericInstructions.expand (cell >>> 7)\n"
    source += "def codeAt (n : Nat) : Nat := initialCode / 9 ^ n\n"
    source += "def root : H3ResidualF2f3.Item :=\n"
    source += "  (55, some ⟨2048, [31, 223, 607], WitegForest.Fraction.one⟩)\n\n"
    source += "def R (path : Option E1052Session9a73.Path) (code : Nat) : Option Nat :=\n"
    source += "  E1052Session9a73.frontierResidual WitegSingleExceptions.filter\n"
    source += "    (WitegRawTerminals.valueAt (WitegForest.makeConfig 10321 53 .sixHoles).tailCap\n"
    source += "      (WitegDyadicFast.fastTable 10321 53 cut))\n"
    source += "    (WitegForest.makeConfig 10321 53 .sixHoles) root path code\n\n"
    for i, point in enumerate(points):
        source += f"def path{i:03d} : Option E1052Session9a73.Path := {path_literal(point['path'])}\n"
    source += f"\nend {NAMESPACE}\n"
    source_text(row_dir / "Checkpoints.lean", source)
    modules = [{"module": BASE_MODULE + ".Checkpoints", "path": str((row_dir / "Checkpoints.lean").relative_to(repo)),
                "status": "definitions_generated", **digest(row_dir / "Checkpoints.lean")}]
    for i in range(120):
        a, b = points[i]["actions"], points[i + 1]["actions"]
        fuel = b - a
        parameters = (f"WitegSingleExceptions.filter 10321 53 .sixHoles cut {fuel} root\n"
                      f"    path{i:03d} (codeAt {a}) path{i+1:03d} (codeAt {b})")
        text = f"import {BASE_MODULE}.Checkpoints\n\nnamespace {NAMESPACE}\n\n"
        text += "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 30000000 in\n"
        text += f"theorem checked{i:03d} :\n  checkCachedFrontierSegment {parameters} = true := by decide +kernel\n\n"
        text += f"theorem transition{i:03d} :\n"
        text += f"    R path{i:03d} (codeAt {a}) = R path{i+1:03d} (codeAt {b}) :=\n"
        text += f"  checkCachedFrontierSegment_preserves_residual {parameters} checked{i:03d}\n\n"
        text += f"end {NAMESPACE}\n"
        file = row_dir / f"Segment{i:03d}.lean"
        source_text(file, text)
        modules.append({"module": BASE_MODULE + f".Segment{i:03d}",
                        "path": str(file.relative_to(repo)), "index": i,
                        "actions_from": a, "actions_to": b, "fuel": fuel,
                        "checked": f"{NAMESPACE}.checked{i:03d}",
                        "transition": f"{NAMESPACE}.transition{i:03d}",
                        "status": "generated_unverified", **digest(file)})
    original_components = [numeric, repo / "lemmas/H3ResidualF2f3/Composition.lean",
                           repo / "lemmas/H3SegmentedF2f3/Adapter.lean", frontier]
    manifest = {
        "session_id": SESSION, "claim_commit": CLAIM,
        "scope": "h3_row841_segmented_completion_9a73", "generated_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "target": row, "checkpoint_count": len(points), "segment_count": 120,
        "final_original_action_count": 3837, "explicit_encoded_action_count": 3833,
        "frozen_inputs": {str(p.relative_to(repo)) if p.is_relative_to(repo) else str(p): digest(p)
                          for p in [frontier, points_path, binding_path, numeric]},
        "modules": modules, "pilots_authorized": sorted(PILOTS),
        "generated_source_bytes": sum(m["bytes"] for m in modules),
        "original_and_generic_source_bytes": sum(p.stat().st_size for p in original_components),
        "sum_excluding_final_chain_and_import_deduplication": sum(m["bytes"] for m in modules) + sum(p.stat().st_size for p in original_components),
        "original_row_841_proved": False, "whole_H3_proved": False, "stock_verdict": None,
        "execution_policy": "Only pilots 000, 060, 119 may run until root evaluates measurements.",
    }
    dump(out / "generated-manifest.json", manifest)
    return points, manifest


def command(repo: Path, out: Path, name: str, cwd: Path, argv: list[str], inputs: list[Path], env: dict) -> dict:
    runner = repo / "verification/erdos1052/session-9a73/h3-compact/run_bounded.py"
    root_name = name
    attempt = 1
    while (out / f"{name}.json").exists():
        attempt += 1
        name = f"{root_name}-attempt{attempt:02d}"
    call = [sys.executable, str(runner), "--name", name, "--out", str(out), "--cwd", str(cwd)]
    for path in inputs:
        call.extend(["--input", str(path)])
    call.extend(["--", *argv])
    result = subprocess.run(call, env=env, text=True, capture_output=True)
    print(result.stdout, end="", flush=True)
    if result.stderr:
        print(result.stderr, file=sys.stderr, end="", flush=True)
    record_path = out / f"{name}.json"
    if not record_path.exists():
        raise RuntimeError(f"runner failed without receipt: {argv}")
    record = json.loads(record_path.read_text())
    record["receipt_file"] = str(record_path)
    record["accepted_resource_and_exit_gate"] = result.returncode == 0
    return record


def run_pilot(repo: Path, row_dir: Path, out: Path, index: int, points: list[dict], lean: str, kernel: str) -> dict:
    if index not in PILOTS:
        raise RuntimeError("full execution is not authorized by this pilot task")
    pilot_dir = out / f"pilot-{index:03d}"
    pilot_dir.mkdir(parents=True, exist_ok=True)
    flags = ["-j1", "-M3500", "-DElab.async=false", "-DwarningAsError=true",
             "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
    env = os.environ.copy()
    env.update(LEAN_NUM_THREADS="1", LEAN_IMPORT_WORKERS="1")
    # LeanChecker reverse-maps object paths using the first containing root.
    # The nested audit root must precede the repository root.
    env["LEAN_PATH"] = ":".join([str(pilot_dir), str(repo.parent / "e1052-build"), str(repo)])
    checkpoint = row_dir / "Checkpoints.lean"
    segment = row_dir / f"Segment{index:03d}.lean"
    module = BASE_MODULE + f".Segment{index:03d}"
    a, b = points[index]["actions"], points[index + 1]["actions"]
    fuel = b - a
    dependencies = [repo / "lemmas/E1052Session9a73/Frontier.lean", checkpoint, segment]
    commands = []
    summary = {"session_id": SESSION, "pilot_index": index, "actions_from": a, "actions_to": b,
               "fuel": fuel, "commands": commands, "pilot_proved": False,
               "original_row_841_proved": False, "whole_H3_proved": False, "stock_verdict": None}
    for file in dependencies:
        shutil.copyfile(file, pilot_dir / ("input-" + file.name))
    steps = [
        ("checkpoints-source", repo, [lean, *flags, "-o", str(checkpoint.with_suffix('.olean')), str(checkpoint)], dependencies),
        ("checkpoints-kernel", repo, [kernel, "-v", BASE_MODULE + ".Checkpoints"], [checkpoint, checkpoint.with_suffix('.olean')]),
        ("segment-source", repo, [lean, *flags, "-o", str(segment.with_suffix('.olean')), str(segment)], dependencies),
        ("segment-kernel", repo, [kernel, "-v", module], [*dependencies, segment.with_suffix('.olean')]),
    ]
    # The immutable definitions object is shared; do not rewrite it while other
    # workers import it. Reuse only the exact object already source- and kernel-
    # checked in pilot000, retaining the original receipts and all input hashes.
    baseline = out / "pilot-000"
    checkpoint_receipts = [baseline / "checkpoints-source.json", baseline / "checkpoints-kernel.json"]
    if index != 0 and all(p.exists() for p in checkpoint_receipts):
        prior = [json.loads(p.read_text()) for p in checkpoint_receipts]
        reusable = all(r["exit_code"] == 0 and r["source_before"] == r["source_after"]
                       and not any(r[k] for k in ("timed_out", "memory_limit_hit", "output_limit_hit"))
                       and all(Path(p).exists() and digest(Path(p)) == h for p, h in r["source_after"].items())
                       for r in prior)
        if reusable:
            for p, r in zip(checkpoint_receipts, prior):
                commands.append({**r, "reused_from": str(p), "accepted_resource_and_exit_gate": True})
            steps = steps[2:]
            dump(pilot_dir / "summary.json", summary)
    for name, cwd, argv, inputs in steps:
        record = command(repo, pilot_dir, name, cwd, argv, inputs, env)
        commands.append(record)
        dump(pilot_dir / "summary.json", summary)
        if not record["accepted_resource_and_exit_gate"]:
            return summary
    parameters = (f"WitegSingleExceptions.filter 10321 53 .sixHoles cut {fuel} root\n"
                  f"    path{index:03d} (codeAt {a}) path{index+1:03d} (codeAt {b})")
    audit = f"import {module}\n\nopen E1052Session9a73 {NAMESPACE}\n\n"
    audit += f"example : checkCachedFrontierSegment {parameters} = true := checked{index:03d}\n\n"
    audit += f"example : R path{index:03d} (codeAt {a}) = R path{index+1:03d} (codeAt {b}) := transition{index:03d}\n\n"
    audit += f"#print axioms {NAMESPACE}.checked{index:03d}\n"
    audit += f"#print axioms {NAMESPACE}.transition{index:03d}\n"
    audit_module = f"Pilot{index:03d}Audit"
    audit_path = pilot_dir / f"{audit_module}.lean"
    audit_path.write_text(audit)
    for name, argv, inputs in [
        ("audit-source", [lean, *flags, "-o", str(audit_path.with_suffix('.olean')), audit_path.name], [*dependencies, audit_path]),
        ("audit-kernel", [kernel, "-v", audit_module], [*dependencies, audit_path, audit_path.with_suffix('.olean')]),
    ]:
        record = command(repo, pilot_dir, name, pilot_dir, argv, inputs, env)
        commands.append(record)
        dump(pilot_dir / "summary.json", summary)
        if not record["accepted_resource_and_exit_gate"]:
            return summary
    audit_record = commands[-2]
    stdout = (pilot_dir / audit_record["stdout"]["path"]).read_text()
    reported = set()
    for group in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", stdout, re.S):
        reported.update(x.strip() for x in group.split(",") if x.strip())
    for theorem in [f"checked{index:03d}", f"transition{index:03d}"]:
        if f"{NAMESPACE}.{theorem}" not in stdout:
            raise RuntimeError("missing named axiom report")
    if not reported <= PERMITTED_AXIOMS:
        raise RuntimeError(f"nonstandard axioms reported: {reported - PERMITTED_AXIOMS}")
    summary.update(pilot_proved=True, permitted_axioms=sorted(PERMITTED_AXIOMS),
                   reported_axioms=sorted(reported), exact_contracts_checked=2,
                   compiled_object=digest(segment.with_suffix('.olean')),
                   source_sha256=digest(segment)["sha256"])
    dump(pilot_dir / "summary.json", summary)
    print(json.dumps({"pilot_index": index, "pilot_proved": True,
                      "reported_axioms": sorted(reported)}), flush=True)
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[5])
    parser.add_argument("--pilot", type=int, choices=sorted(PILOTS))
    args = parser.parse_args()
    repo = args.repo.resolve()
    out = Path(__file__).resolve().parent
    evidence = out.parent / "generator/evidence"
    row_dir = repo / "lemmas/E1052Session9a73/Row841"
    policy_path = out / "experiment.json"
    if not policy_path.exists():
        started = time.time()
        dump(policy_path, {"session_id": SESSION, "started_epoch": started,
                           "deadline_epoch": started + 2700, "command_seconds": 300,
                           "rss_mib": 3500, "threads": 1, "pilots": sorted(PILOTS)})
    policy = json.loads(policy_path.read_text())
    if time.time() >= policy["deadline_epoch"]:
        raise RuntimeError("row proof pilot experiment budget exhausted")
    points, manifest = create_sources(repo, evidence, row_dir, out)
    print(json.dumps({"generated_modules": len(manifest["modules"]),
                      "generated_source_bytes": manifest["generated_source_bytes"],
                      "sum_excluding_final_chain": manifest["sum_excluding_final_chain_and_import_deduplication"]}), flush=True)
    if args.pilot is not None:
        lean, kernel = shutil.which("lean"), shutil.which("leanchecker")
        if lean is None or kernel is None:
            raise RuntimeError("source the exact Lean runtime env.sh before running pilots")
        result = run_pilot(repo, row_dir, out, args.pilot, points, lean, kernel)
        if not result["pilot_proved"]:
            raise SystemExit(1)


if __name__ == "__main__":
    main()
