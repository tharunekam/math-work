#!/usr/bin/env python3
"""Source-bound native verification of the exact packed-residual bridge.

Reuses only the separately checked original baseline objects after comparing
their current hashes with baseline-receipt.json. It freshly compiles both new
proof modules and independently stated contracts, audits every new public
declaration, and performs a fresh native kernel traversal of the final import
closure. A receipt is written on success or failure; no failure is acceptance.
"""

import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import time


PUBLIC = [
    "digit", "tail", "expand_zero", "expand_step", "digit_lt_nine",
    "expand_mod_nine", "expand_div_nine", "expandCursor", "packedAdvance",
    "packedAdvance_exact", "packedAdvance_sound", "packedAdvance_preserves_residual",
    "compose_packed_segments", "packed_decode_of_advance", "cachedPackedAdvance",
    "cachedPackedAdvance_eq", "cachedPackedAdvance_exact", "checkPackedSegment",
    "checkPackedSegment_sound", "checkPackedSegment_preserves_residual",
    "packed_test_of_advance",
]
CONTRACTS = [
    "packed_advance_commutes", "packed_decoder_completion", "cached_packed_advance_commutes",
    "checked_segment_sound", "checked_segment_residual", "two_segments_compose",
    "literal_original_test",
]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_VERSION = "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--runtime", type=Path, required=True)
    parser.add_argument("--bin-dir", type=Path, required=True)
    parser.add_argument("--report-dir", type=Path, required=True)
    args = parser.parse_args()
    repo, runtime, bindir, report = [p.resolve() for p in
        (args.repository, args.runtime, args.bin_dir, args.report_dir)]
    report.mkdir(parents=True, exist_ok=False)
    streams = report / "streams"
    streams.mkdir()
    env = dict(os.environ, PATH=str(bindir) + os.pathsep + os.environ.get("PATH", ""),
               LEAN_PATH=str(runtime), LEAN_NUM_THREADS="1")
    receipt = {
        "session_id": "sess-20261214-0603-a4gm", "scope": "packed_advance_exact_a4gm",
        "started_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "status": "in_progress", "official_stock_checked": False,
        "new_literal_rows_proved": 0, "registered_H3_proved": False,
        "environment": {k: env[k] for k in ("PATH", "LEAN_PATH", "LEAN_NUM_THREADS")},
        "commands": [], "sources": [], "baseline_objects": [],
        "public_declarations": PUBLIC, "literal_contracts": CONTRACTS,
    }

    def save():
        (report / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")

    def run(label, argv, seconds=300):
        out, err = streams / (label + ".stdout"), streams / (label + ".stderr")
        record = {"label": label, "argv": list(map(str, argv)), "cwd": str(runtime),
                  "timeout_seconds": seconds}
        receipt["commands"].append(record)
        start = time.monotonic()
        with out.open("wb") as stdout, err.open("wb") as stderr:
            process = subprocess.Popen(record["argv"], cwd=runtime, env=env,
                stdout=stdout, stderr=stderr, start_new_session=True)
            try:
                code = process.wait(timeout=seconds)
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGTERM)
                try:
                    process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
                code = process.returncode
                record["timed_out"] = True
        record.update(exit_code=code, wall_seconds=time.monotonic() - start,
            stdout_file=str(out.relative_to(report)), stderr_file=str(err.relative_to(report)),
            stdout_sha256=digest(out), stderr_sha256=digest(err))
        save()
        print(json.dumps({"stage": label, "exit_code": code,
                          "wall_seconds": record["wall_seconds"]}), flush=True)
        if code != 0 or record.get("timed_out"):
            raise RuntimeError("Native stage failed: " + label)
        return out.read_text(), err.read_text()

    try:
        version, _ = run("lean-version", [bindir / "lean", "--version"])
        if version.strip() != EXPECTED_VERSION:
            raise RuntimeError("Unexpected Lean version: " + version.strip())
        receipt["lean_version"] = version.strip()
        receipt["executables"] = {name: {"path": str(bindir / name), "sha256": digest(bindir / name)}
                                   for name in ("lean", "leanchecker")}
        baseline_path = runtime / "baseline-receipt.json"
        baseline = json.loads(baseline_path.read_text())
        receipt["baseline_receipt_sha256"] = digest(baseline_path)
        receipt["baseline_source_commit"] = baseline["source_commit"]
        shutil.copyfile(baseline_path, report / "baseline-receipt.json")
        if baseline["lean_version"] != EXPECTED_VERSION:
            raise RuntimeError("Baseline compiler does not match the current compiler")
        for record in baseline["commands"]:
            if record["exit_code"] != 0:
                raise RuntimeError("Baseline contains an unsuccessful stage")
            module_path = Path(*record["module"].split("."))
            source, obj = runtime / module_path.with_suffix(".lean"), runtime / module_path.with_suffix(".olean")
            if digest(source) != record["source_sha256"] or digest(obj) != record["object_sha256"]:
                raise RuntimeError("Changed baseline source or object: " + record["module"])
            if record["stage"] == "compile":
                receipt["baseline_objects"].append({"module": record["module"],
                    "source_path": str(source), "source_sha256": digest(source),
                    "object_path": str(obj), "object_sha256": digest(obj)})
        evidence = repo / "verification/erdos1052/session-a4gm/packed-residual"
        sources = [
            (repo / "lemmas/E1052SessionA4gm/Expand.lean", Path("lemmas/E1052SessionA4gm/Expand.lean")),
            (repo / "lemmas/E1052SessionA4gm/PackedAdvance.lean", Path("lemmas/E1052SessionA4gm/PackedAdvance.lean")),
            (evidence / "ExpectedTypes.lean", Path("ExpectedTypes.lean")),
        ]
        for source, relative in sources:
            target = runtime / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target)
            receipt["sources"].append({"repository_path": str(source.relative_to(repo)),
                "runtime_path": str(relative), "bytes": source.stat().st_size,
                "sha256": digest(source)})
        actual_public = []
        for source, _ in sources[:2]:
            actual_public += re.findall(r"^(?:def|theorem)\s+(\w+)", source.read_text(), re.M)
        if actual_public != PUBLIC:
            raise RuntimeError("The public declaration inventory differs from the reviewed list")
        actual_contracts = re.findall(r"^theorem\s+(\w+)", sources[2][0].read_text(), re.M)
        if actual_contracts != CONTRACTS:
            raise RuntimeError("The literal contract inventory differs from the reviewed list")
        targets = ["E1052SessionA4gm." + name for name in PUBLIC] + [
            "E1052SessionA4gm.ExpectedTypes." + name for name in CONTRACTS]
        audit = "import ExpectedTypes\n\n" + "\n".join(
            "#print axioms " + name for name in targets) + "\n"
        (runtime / "PublicAxiomAudit.lean").write_text(audit)
        (report / "PublicAxiomAudit.lean").write_text(audit)
        receipt["generated_audit_sha256"] = digest(runtime / "PublicAxiomAudit.lean")
        compile_sources = [relative for _, relative in sources] + [Path("PublicAxiomAudit.lean")]
        for relative in compile_sources:
            module = ".".join(relative.with_suffix("").parts)
            stdout, stderr = run("compile-" + module.replace(".", "_"), [bindir / "lean",
                "-j1", "-DElab.async=false", "-DwarningAsError=true", "-M2800",
                "-o", relative.with_suffix(".olean"), relative])
            receipt["sources"].append({"module": module, "object_sha256": digest(runtime / relative.with_suffix(".olean"))})
            if stderr:
                raise RuntimeError("Unexpected nonempty strict compiler stderr in " + module)
        audits = {}
        axiom_pattern = re.compile(
            r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
            re.S)
        if axiom_pattern.sub("", stdout).strip():
            raise RuntimeError("Unrecognized text outside named axiom reports")
        for match in axiom_pattern.finditer(stdout):
            name, printed = match.groups()
            axioms = [] if not printed else [a.strip() for a in printed.split(",")]
            if name in audits or not set(axioms).issubset(ALLOWED_AXIOMS):
                raise RuntimeError("Duplicate or forbidden axiom report: " + match.group(0))
            audits[name] = axioms
        if list(audits) != targets:
            raise RuntimeError("Incomplete or out-of-order named axiom audit")
        receipt["axioms"] = audits
        kernel_stdout, kernel_stderr = run("fresh-kernel-closure", [bindir / "leanchecker", "--fresh", "--verbose", "PublicAxiomAudit"])
        # LeanChecker.replayFromFresh checks imported and defined constants in
        # one empty environment. Its verbose message names only the target;
        # it does not emit a separate message for every imported module.
        if kernel_stdout != "replaying PublicAxiomAudit with --fresh\n" or kernel_stderr:
            raise RuntimeError("Unexpected fresh native checker output")
        for record in receipt["sources"]:
            if "repository_path" in record:
                if digest(repo / record["repository_path"]) != record["sha256"] or digest(runtime / record["runtime_path"]) != record["sha256"]:
                    raise RuntimeError("A reviewed source changed while verification was running")
        for record in receipt["baseline_objects"]:
            if digest(record["source_path"]) != record["source_sha256"] or digest(record["object_path"]) != record["object_sha256"]:
                raise RuntimeError("A baseline source/object changed during verification")
        receipt["status"] = "accepted_scoped_helper"
        receipt["full_fresh_kernel_import_closure"] = True
        receipt["exit_code"] = 0
    except Exception as error:
        receipt["status"] = "failed"
        receipt["error"] = str(error)
        receipt["exit_code"] = 1
    finally:
        receipt["finished_utc"] = dt.datetime.now(dt.timezone.utc).isoformat()
        save()
    print(json.dumps({"status": receipt["status"], "receipt": str(report / "receipt.json"),
                      "error": receipt.get("error")}), flush=True)
    return receipt["exit_code"]


if __name__ == "__main__":
    sys.exit(main())
