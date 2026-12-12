#!/usr/bin/env python3
"""Bind six frozen sources to strict Lean compilation, without a kernel claim.

This compiler-only milestone reuses seven individually source/object-bound
prerequisites. The subsequent full gate must freshly rebuild and kernel-replay
all selected sources. Existing output/build directories are never overwritten.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
from datetime import datetime, timezone


SESSION = "sess-20261211-2258-08fc"
VERSION = "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"
PRIOR_COMMIT = "680fbb27118995908dd83b3cc5dd57e00d0ca255"
PREFIX = "verification/erdos1052/session-08fc/supplier-dyadic/"
FLAGS = ["-j1", "-DElab.async=false", "-DwarningAsError=true",
         "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "--json"]
ORIGINAL = [
    ("SplitForestDyadic", "54de97dc50f865409a481b60c54a21da8ed46bf8078b5a25727ee72ab907a2de", "842ff7ea991cbad374f6966781a5c3425d168e68", "6af390da62f8dfd77bf9f1785ae60ffc176ec56fbdb00f0d88b92d812570c717"),
    ("SplitForestProducts", "eb79bc4381767b3411cc438049e3922dab0a136e6e6f0b4291bc88b2492cc877", "3cc7220c149abf9c081b7f4396d67ac38fb7685a", "ad3c9ed64f39005cd188b4e8164b73948fd64916d2b731a20dad68dd8163f20c"),
    ("SplitForestValuations", "bcebb260b51d8f5f65d3198f0b03094e23cf425cd8bdc7d2cb46e36b29488476", "ea9de79c4cfb535e63a982432fcbad13d5bd1774", "7b961d750a55d101aeccd313b44b81af97a66a45efb6499c27e3d5a8a53d1859"),
    ("SplitForestCancellation", "4ac9c76d0bd574bb46b2f5c477fc65045670b85dbaa2e91eab69cfc1ba8bc424", "0325b905ec616aaa22482685023e739a44e65ed4", "06a702e379e1e17826480c9cbd6b75e5aefbf3fb63279a07f68591fb24260719"),
    ("SplitForestAnchors", "92329b35f25a984c7c99bbcf508e3eb293445a73cf723c9c5dba739293d8d7a1", "95ebf77ca7fb22f838729003ba62902289d21bea", "9ffabc61aae93564fb4efaa60e1e91ef0c66a60ff43f33b3eef90955a526466c"),
    ("SplitForestBound", "bf49f81de3bd66f99d47d2e9ad4634ec1d2b72984f06f291d42d5dbb89dde703", "5a6d0999f0dcfbf46b7f46c6eae79321e1dd4526", "dc635886be221a856bb6a198d5be6655fc43c36b782592fd2515be6900d84961"),
    ("SplitForestReachability", "ffc37966ea6eab3fa2bc80f82b64ab65fb6020e6be2b3863ab51e01decedddf0", "074457f5f7e214ca1ae7813ec2e308e2acdc6fc0", "18e6ca411cbd2a240ce664fb10eb39011032f15e981c6f20b8977dce782e57d3"),
]
NORMAL_NAMES = ["total_binary", "normalized_cross", "strict_euler_cap",
                "vertex_gt_one", "vertex_gt_level", "threshold_cross", "threshold_cross_strict"]
EULER_NAMES = ["euler_gap_cons", "linear_le_gap", "weighted_prod_le_linear",
               "weighted_prod_le_gap", "gap_le_weighted_euler"]
SCALE_NAMES = ["scaled_mass_lt", "scaled_mass_near", "scaled_mass_near_strict"]
SOURCES = [
    ("SupplierDyadic08fc.Normalization", "lemmas/SupplierDyadic08fc/Normalization.lean", "3f8b443d05dc4051ebe9b298407b6f571bfb1eb1840eac5128b85269ddeefd54", "source", NORMAL_NAMES),
    ("SupplierDyadic08fc.EulerProducts", "lemmas/SupplierDyadic08fc/EulerProducts.lean", "72f6aa662f41a53eeb8792f2fc27672167c83d3279e93b678b82ef6c0c1dbbee", "source", EULER_NAMES),
    ("SupplierDyadic08fc.Scale", "lemmas/SupplierDyadic08fc/Scale.lean", "4addb5039bb22af39d631e7c776211528c2a914c92c68c347bbf84f3951eb549", "source", SCALE_NAMES),
    ("SupplierDyadic08fc.NormalizationContract", PREFIX + "NormalizationContract.lean", "4d38e8d9ee03d48e6c3056c3facc3afe214366e2fe1abf72718f96a89f6b9cb4", "contract", NORMAL_NAMES),
    ("SupplierDyadic08fc.EulerProductsContract", PREFIX + "euler-products-contract.lean", "c712e15dd443a50e77e25958d803df95ab5d2b3664b359a5c24d72df2a78f4a5", "contract", ["gap_step", "linear_bound", "weighted_linear", "weighted_excess", "telescoping"]),
    ("SupplierDyadic08fc.ScaleContract", PREFIX + "ScaleContract.lean", "1ed82e01146adef4c8b36cc8dd1674aa8ceca8c6f23419e649393533650ebb80", "contract", SCALE_NAMES),
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def blob(data: bytes) -> str:
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def utc() -> str:
    return datetime.now(timezone.utc).isoformat()


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--dependencies", type=Path, required=True)
    parser.add_argument("--prior-receipt", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    parser.add_argument("--build-dir", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    for key in vars(args):
        setattr(args, key, getattr(args, key).resolve())
    if args.output.exists() or args.build_dir.exists():
        parser.error("Output and build directories must both be new; existing evidence is preserved.")
    args.output.mkdir(parents=True)
    args.build_dir.mkdir(parents=True)
    (args.output / "logs").mkdir()
    receipt = {
        "schema": 1, "session": SESSION, "started_utc": utc(), "status": "running",
        "scope": "Strict compiler milestone for exactly three proof modules and three explicit contracts",
        "kernel_pending": True, "independent_kernel_replay": False,
        "fresh_dependency_compilation": False,
        "canonical_free_component_construction": False,
        "registered_root_or_stock_verdict": None,
        "flags": FLAGS, "commands": [], "dependencies": [], "sources": [],
        "invocation": [sys.executable, str(Path(__file__).resolve()), *sys.argv[1:]],
        "driver_sha256": digest(Path(__file__).read_bytes()),
    }

    def save() -> None:
        (args.output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

    def run(label: str, command: list[str], cwd: Path, env: dict[str, str] | None = None) -> bytes:
        started = time.monotonic()
        process = subprocess.run(command, cwd=cwd, env=env, capture_output=True, check=False)
        streams = {}
        for name, data in [("stdout", process.stdout), ("stderr", process.stderr)]:
            rel = "logs/" + label + "." + name
            (args.output / rel).write_bytes(data)
            streams[name] = {"path": rel, "bytes": len(data), "sha256": digest(data)}
        entry = {"label": label, "command": command, "cwd": str(cwd),
                 "exit_code": process.returncode, "seconds": round(time.monotonic() - started, 6), **streams}
        if env is not None:
            entry["environment_overrides"] = {"LEAN_PATH": env["LEAN_PATH"]}
        receipt["commands"].append(entry)
        save()
        if process.returncode:
            raise RuntimeError(f"{label}: command exited {process.returncode}; see preserved streams")
        if process.stderr:
            raise RuntimeError(f"{label}: nonempty stderr; see preserved stream")
        return process.stdout

    try:
        head = run("parent-git-head", ["git", "rev-parse", "HEAD"], args.repository).decode().strip()
        receipt["parent_git_head"] = head
        receipt["new_source_binding"] = "frozen SHA256 and Git blob; not assumed present in parent HEAD"
        version = run("lean-version", [str(args.lean), "--version"], args.build_dir).decode().strip()
        if version != VERSION:
            raise RuntimeError(f"Unexpected Lean version: {version}")
        receipt["lean"] = {"path": str(args.lean), "version": version,
                           "binary_sha256": digest(args.lean.read_bytes())}
        prior_raw = args.prior_receipt.read_bytes()
        prior = json.loads(prior_raw)
        if prior["source_commit"] != PRIOR_COMMIT or prior["state"] != "all_seven_compiled_cleanly":
            raise RuntimeError("Prior prerequisite receipt does not have the expected commit/state")
        (args.output / "prior-prerequisites-receipt.json").write_bytes(prior_raw)
        receipt["prior_prerequisites"] = {"source_commit": PRIOR_COMMIT,
            "receipt_sha256": digest(prior_raw), "receipt_copy": "prior-prerequisites-receipt.json",
            "std_install_receipt_sha256": prior["std_install_receipt_sha256"]}
        prior_sources = {entry["module"]: entry for entry in prior["sources"]}
        for index, (module, source_hash, git_blob, object_hash) in enumerate(ORIGINAL, 1):
            rel = "lemmas/" + module + ".lean"
            committed = run(f"dependency-{index}-git-source", ["git", "show", head + ":" + rel], args.repository)
            working = (args.repository / rel).read_bytes()
            staged = (args.dependencies / (module + ".lean")).read_bytes()
            original_object = (args.dependencies / (module + ".olean")).read_bytes()
            previous = prior_sources[module]
            if not (committed == working == staged and digest(committed) == source_hash and blob(committed) == git_blob):
                raise RuntimeError(f"{module}: original Git/working/stage source bytes do not match their frozen binding")
            if not (previous["sha256"] == source_hash and previous["git_blob"] == git_blob and
                    previous["objects"][module + ".olean"] == object_hash and digest(original_object) == object_hash):
                raise RuntimeError(f"{module}: prior-stage object binding does not match")
            copy = Path("sources") / rel
            (args.output / copy).parent.mkdir(parents=True, exist_ok=True)
            (args.output / copy).write_bytes(committed)
            (args.build_dir / (module + ".lean")).write_bytes(committed)
            (args.build_dir / (module + ".olean")).write_bytes(original_object)
            receipt["dependencies"].append({"module": module, "source_path": rel,
                "source_copy": str(copy), "sha256": source_hash, "git_blob": git_blob,
                "source_bytes": len(committed), "object_sha256": object_hash,
                "object_bytes": len(original_object), "current_head_matches": True,
                "working_tree_matches": True, "prior_stage_matches": True,
                "object_reused_for_compiler_only": True})
            save()
        for module, rel, expected, kind, names in SOURCES:
            raw = (args.repository / rel).read_bytes()
            if digest(raw) != expected:
                raise RuntimeError(f"{rel}: changed from the explicitly frozen SHA256")
            forbidden = re.findall(r"\b(?:sorry|admit|axiom)\b", raw.decode())
            if forbidden:
                raise RuntimeError(f"{rel}: forbidden proof token(s): {forbidden}")
            copy = Path("sources") / rel
            (args.output / copy).parent.mkdir(parents=True, exist_ok=True)
            (args.output / copy).write_bytes(raw)
            staged_rel = Path(*module.split(".")).with_suffix(".lean")
            (args.build_dir / staged_rel).parent.mkdir(parents=True, exist_ok=True)
            (args.build_dir / staged_rel).write_bytes(raw)
            receipt["sources"].append({"module": module, "source_path": rel, "source_copy": str(copy),
                "kind": kind, "sha256": expected, "git_blob": blob(raw), "source_bytes": len(raw),
                "staged_source": str(staged_rel), "public_declarations": names,
                "forbidden_tokens": [], "expected_axiom_reports": re.findall(r"^#print axioms (\S+)\s*$", raw.decode(), re.M)})
        environment = os.environ.copy()
        environment["LEAN_PATH"] = str(args.build_dir)
        for index, entry in enumerate(receipt["sources"], 1):
            source = Path(entry["staged_source"])
            output = source.with_suffix(".olean")
            stdout = run(f"compile-{index}", [str(args.lean), *FLAGS, "--root=.", "-o", str(output), str(source)], args.build_dir, environment)
            reports = []
            for line in stdout.decode().splitlines():
                item = json.loads(line)
                if item.get("severity") != "information":
                    raise RuntimeError(f"{entry['module']}: output other than an expected axiom information message")
                message = item.get("data", "")
                match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", message)
                if match is None:
                    raise RuntimeError(f"{entry['module']}: unexpected information message: {message}")
                axioms = [] if not match[2] else [name.strip() for name in match[2].split(",")]
                if not set(axioms) <= ALLOWED_AXIOMS:
                    raise RuntimeError(f"{entry['module']}: nonstandard axiom report")
                reports.append({"declaration": match[1], "axioms": axioms})
            if [item["declaration"] for item in reports] != entry["expected_axiom_reports"]:
                raise RuntimeError(f"{entry['module']}: expected/actual axiom-report sequence differs")
            if entry["kind"] == "source" and stdout:
                raise RuntimeError(f"{entry['module']}: proof source output must be empty")
            object_raw = (args.build_dir / output).read_bytes()
            entry.update({"status": "compiled_cleanly", "object_path": str(args.build_dir / output),
                "object_sha256": digest(object_raw), "object_bytes": len(object_raw), "axiom_reports": reports})
            save()
        for _, rel, expected, _, _ in SOURCES:
            if digest((args.repository / rel).read_bytes()) != expected:
                raise RuntimeError(f"{rel}: source changed during the milestone")
        final_head = run("ending-git-head", ["git", "rev-parse", "HEAD"], args.repository).decode().strip()
        receipt["ending_git_head"] = final_head
        receipt["parent_head_stable"] = final_head == head
        receipt["proof_declarations"] = 15
        receipt["explicit_type_contracts"] = 15
        receipt["named_axiom_report_count"] = sum(len(entry["axiom_reports"]) for entry in receipt["sources"])
        receipt["euler_product_named_axioms_pending_full_gate"] = True
        receipt["status"] = "six_strict_compilations_passed_kernel_pending"
        receipt["finished_utc"] = utc()
        save()
        print(json.dumps({"status": receipt["status"], "receipt": str(args.output / "receipt.json"),
                          "receipt_sha256": digest((args.output / "receipt.json").read_bytes()),
                          "parent_git_head": head, "kernel_pending": True}, indent=2))
        return 0
    except Exception as error:
        receipt["status"] = "failed"
        receipt["error"] = repr(error)
        receipt["finished_utc"] = utc()
        save()
        print(str(error), file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
