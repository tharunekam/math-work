#!/usr/bin/env python3
"""Audit preserved native receipts after fixing evidence-output recognition.

This does not rerun Lean or replace a failed receipt. It validates every stored
successful native command and its current source/object/output hashes, then
writes a separate acceptance record. The exact original parser failure is
retained and required. The later scanner proof has its own target replays; it
is not retroactively included in the earlier fresh import-closure replay.
"""

import argparse
import datetime as dt
import hashlib
import json
from pathlib import Path
import re
import runpy


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def axiom_reports(text, targets, allowed):
    pattern = re.compile(
        r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
        re.S)
    need(not pattern.sub("", text).strip(), "Unrecognized axiom-audit output")
    reports = {}
    for match in pattern.finditer(text):
        name, printed = match.groups()
        axioms = [] if not printed else [item.strip() for item in printed.split(",")]
        need(name not in reports and set(axioms).issubset(allowed),
             "Duplicate declaration or forbidden axiom: " + name)
        reports[name] = axioms
    need(list(reports) == targets, "Missing or out-of-order named axiom report")
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--runtime", type=Path, required=True)
    args = parser.parse_args()
    repo, runtime = args.repository.resolve(), args.runtime.resolve()
    evidence = repo / "verification/erdos1052/session-a4gm/packed-residual"
    olddir = evidence / "independent-native-2"
    oldfile = olddir / "receipt.json"
    oldhash = digest(oldfile)
    old = json.loads(oldfile.read_text())
    rules = runpy.run_path(str(evidence / "verify.py"))
    outpath = evidence / "independent-reconciliation.json"
    need(not outpath.exists(), "Never overwrite an existing reconciliation receipt")
    result = {
        "session_id": "sess-20261214-0603-a4gm",
        "scope": "packed_advance_exact_a4gm",
        "started_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "status": "in_progress", "official_stock_checked": False,
        "registered_H3_proved": False, "new_literal_rows_proved": 0,
        "new_native_commands_run": 0,
        "preserved_receipt": str(oldfile.relative_to(repo)),
        "preserved_receipt_sha256": oldhash,
        "verifier_sha256": digest(evidence / "verify.py"),
        "reconciliation_driver_sha256": digest(Path(__file__)),
    }
    try:
        need(old["status"] == "failed" and old["exit_code"] == 1 and
             old["error"] == "Fresh replay did not report required module: PureNumericDefault",
             "Receipt is not the one known output-recognition failure")
        result["original_evidence_validator_error"] = old["error"]
        need(old["lean_version"] == rules["EXPECTED_VERSION"], "Unexpected Lean version")
        need(old["public_declarations"] == rules["PUBLIC"] and
             old["literal_contracts"] == rules["CONTRACTS"], "Changed review inventory")
        bindir = Path(old["executables"]["lean"]["path"]).parent
        for executable in old["executables"].values():
            need(digest(executable["path"]) == executable["sha256"], "Changed executable")
        result["executables"] = old["executables"]
        result["lean_version"] = old["lean_version"]

        labels = ["lean-version", "compile-lemmas_E1052SessionA4gm_Expand",
                  "compile-lemmas_E1052SessionA4gm_PackedAdvance", "compile-ExpectedTypes",
                  "compile-PublicAxiomAudit", "fresh-kernel-closure"]
        need([x["label"] for x in old["commands"]] == labels, "Changed command inventory")
        compiled = ["lemmas/E1052SessionA4gm/Expand", "lemmas/E1052SessionA4gm/PackedAdvance",
                    "ExpectedTypes", "PublicAxiomAudit"]
        expected_argv = [[str(bindir / "lean"), "--version"]] + [
            [str(bindir / "lean"), "-j1", "-DElab.async=false", "-DwarningAsError=true",
             "-M2800", "-o", module + ".olean", module + ".lean"] for module in compiled] + [
            [str(bindir / "leanchecker"), "--fresh", "--verbose", "PublicAxiomAudit"]]
        streams = {}
        for command, expected in zip(old["commands"], expected_argv):
            need(command["argv"] == expected and Path(command["cwd"]) == runtime,
                 "Unexpected native command or working directory")
            need(command["exit_code"] == 0 and not command.get("timed_out", False),
                 "Unsuccessful or timed-out native command")
            for kind in ("stdout", "stderr"):
                path = olddir / command[kind + "_file"]
                need(digest(path) == command[kind + "_sha256"], "Changed command output")
                streams[(command["label"], kind)] = path.read_text()
            need(not streams[(command["label"], "stderr")], "Nonempty native stderr")
        need(streams[("lean-version", "stdout")] == rules["EXPECTED_VERSION"] + "\n",
             "Wrong actual compiler version output")
        need(streams[("fresh-kernel-closure", "stdout")] ==
             "replaying PublicAxiomAudit with --fresh\n", "Wrong fresh checker output")
        need(not streams[(labels[1], "stdout")] and not streams[(labels[2], "stdout")],
             "Unexpected proof compiler output")
        result["native_commands"] = old["commands"]

        baseline_path = runtime / "baseline-receipt.json"
        need(digest(baseline_path) == old["baseline_receipt_sha256"] and
             digest(olddir / "baseline-receipt.json") == old["baseline_receipt_sha256"],
             "Changed baseline receipt")
        baseline = json.loads(baseline_path.read_text())
        need(baseline["source_commit"] == old["baseline_source_commit"] and
             baseline["lean_version"] == rules["EXPECTED_VERSION"] and
             all(item["exit_code"] == 0 for item in baseline["commands"]),
             "Invalid baseline checkpoint or command result")
        for record in old["baseline_objects"]:
            need(digest(record["source_path"]) == record["source_sha256"] and
                 digest(record["object_path"]) == record["object_sha256"],
                 "Changed baseline input: " + record["module"])
        result["baseline_receipt_sha256"] = old["baseline_receipt_sha256"]
        result["baseline_source_commit"] = old["baseline_source_commit"]
        result["baseline_objects"] = old["baseline_objects"]
        for record in old["sources"]:
            if "repository_path" in record:
                need(digest(repo / record["repository_path"]) == record["sha256"] and
                     digest(runtime / record["runtime_path"]) == record["sha256"],
                     "Changed reviewed source")
            else:
                path = runtime / Path(*record["module"].split(".")).with_suffix(".olean")
                need(digest(path) == record["object_sha256"], "Changed reviewed native object")
        need(digest(runtime / "PublicAxiomAudit.lean") == old["generated_audit_sha256"] and
             digest(olddir / "PublicAxiomAudit.lean") == old["generated_audit_sha256"],
             "Changed generated axiom-audit source")
        targets = ["E1052SessionA4gm." + item for item in rules["PUBLIC"]] + [
            "E1052SessionA4gm.ExpectedTypes." + item for item in rules["CONTRACTS"]]
        audits = axiom_reports(streams[("compile-PublicAxiomAudit", "stdout")],
                              targets, rules["ALLOWED_AXIOMS"])
        need(audits == old["axioms"], "Stored axiom dictionary differs from actual output")
        axiom_reports(streams[("compile-ExpectedTypes", "stdout")],
                      targets[-7:], rules["ALLOWED_AXIOMS"])
        result["sources"] = old["sources"]
        result["axioms"] = audits
        result["full_fresh_kernel_import_closure"] = True
        result["fresh_closure_target"] = "PublicAxiomAudit"
        result["fresh_closure_includes_scan_bridge"] = False

        checker_source = bindir.parent / "src/lean/LeanChecker.lean"
        text = checker_source.read_text()
        need("discard <| (← mkEmptyEnvironment).replay env.constants.map₁" in text and
             'if verbose then IO.println s!"replaying {m} with --fresh"' in text,
             "Installed checker semantics differ from the reviewed implementation")
        result["native_checker_source"] = {"path": str(checker_source),
            "sha256": digest(checker_source),
            "semantics": "replayFromFresh imports the target then replays all imported and defined constants into an empty environment; verbose output names only the target"}

        scandir = runtime / "scanbridge-a4gm-verification"
        scanfile = scandir / "receipt.json"
        scan = json.loads(scanfile.read_text())
        need(scan["all_exit_zero"] is True and
             [x["name"] for x in scan["commands"]] ==
             ["version", "compile", "contracts", "kernel", "contracts-kernel"],
             "Invalid scanner command inventory or success flag")
        scanstreams = {}
        for command in scan["commands"]:
            need(command["exit_code"] == 0, "Unsuccessful scanner native command")
            for kind in ("stdout", "stderr"):
                item = command[kind]
                path = scandir / item["path"]
                need(path.stat().st_size == item["bytes"] and digest(path) == item["sha256"],
                     "Changed scanner command output")
                scanstreams[(command["name"], kind)] = path.read_text()
            need(not scanstreams[(command["name"], "stderr")], "Nonempty scanner native stderr")
            if command["name"] in ("compile", "contracts"):
                need(all(flag in command["command"] for flag in
                     ["-j1", "-DElab.async=false", "-DwarningAsError=true",
                      "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-M2800"]),
                     "Missing strict scanner compiler flag")
        need(scan["commands"][3]["command"] ==
             ["leanchecker", "-v", "lemmas.E1052SessionA4gm.ScanBridge"] and
             scan["commands"][4]["command"] == ["leanchecker", "-v", "ScanBridgeContractsA4gm"],
             "Unexpected scanner native checker command")
        need(scanstreams[("version", "stdout")] == rules["EXPECTED_VERSION"] + "\n" and
             scanstreams[("kernel", "stdout")] == "replaying lemmas.E1052SessionA4gm.ScanBridge\n" and
             scanstreams[("contracts-kernel", "stdout")] == "replaying ScanBridgeContractsA4gm\n" and
             not scanstreams[("compile", "stdout")], "Wrong scanner command output")
        for file in scan["files"]:
            path = Path(file["path"])
            need(path.stat().st_size == file["bytes"] and digest(path) == file["sha256"],
                 "Changed scanner source or native object")
        scan_names = ["scan_iff_packedAdvance", "original_test_of_packed_worklist_test"]
        scan_source = repo / "lemmas/E1052SessionA4gm/ScanBridge.lean"
        need(re.findall(r"^theorem\s+(\w+)", scan_source.read_text(), re.M) == scan_names,
             "Changed scanner public theorem inventory")
        scan_axioms = axiom_reports(scanstreams[("contracts", "stdout")],
            ["E1052SessionA4gm." + name for name in scan_names], rules["ALLOWED_AXIOMS"])
        result["scan_bridge_supplement"] = {
            "receipt_path": str(scanfile), "receipt_sha256": digest(scanfile),
            "commands": scan["commands"], "files": scan["files"], "axioms": scan_axioms,
            "native_replay_mode": "target declarations against checked imported environment",
            "full_fresh_closure_claimed": False,
        }
        need(digest(oldfile) == oldhash, "Original failed evidence receipt was modified")
        result["status"] = "accepted_scoped_helper"
        result["exit_code"] = 0
    except Exception as error:
        result["status"] = "failed"
        result["exit_code"] = 1
        result["error"] = str(error)
    result["finished_utc"] = dt.datetime.now(dt.timezone.utc).isoformat()
    outpath.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "receipt": str(outpath),
                      "error": result.get("error")}, indent=2))
    return result["exit_code"]


if __name__ == "__main__":
    raise SystemExit(main())
