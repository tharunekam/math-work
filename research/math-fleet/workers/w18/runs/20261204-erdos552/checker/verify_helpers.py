"""Compile exact w18 helper snapshots; this is not an official root checker."""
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
import time


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_words(text: str) -> list[str]:
    """Ignore nested Lean comments and string literals for the lexical screen."""
    result = []
    i = 0
    depth = 0
    string = False
    while i < len(text):
        pair = text[i:i + 2]
        if depth:
            if pair == "/-":
                depth += 1
                i += 2
            elif pair == "-/":
                depth -= 1
                i += 2
            else:
                i += 1
        elif string:
            if text[i] == "\\":
                i += 2
            elif text[i] == '"':
                string = False
                i += 1
            else:
                i += 1
        elif pair == "/-":
            depth = 1
            i += 2
            result.append(" ")
        elif pair == "--":
            end = text.find("\n", i)
            i = len(text) if end < 0 else end
            result.append(" ")
        elif text[i] == '"':
            string = True
            i += 1
            result.append(" ")
        else:
            result.append(text[i])
            i += 1
    return re.findall(r"[A-Za-z_][A-Za-z0-9_']*", "".join(result))


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--packet", required=True, type=Path)
    parser.add_argument("--formal", required=True, type=Path)
    parser.add_argument("--results", required=True, type=Path)
    parser.add_argument("--lean", required=True, type=Path)
    args = parser.parse_args()
    packet, formal, results, lean = (p.resolve() for p in
                                    [args.packet, args.formal, args.results, args.lean])
    results.mkdir(parents=True, exist_ok=True)
    work = results / "sources"
    work.mkdir(exist_ok=True)
    manifest = json.loads((packet / "checker/manifest.json").read_text())
    actual_fc = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=formal,
                                        text=True).strip()
    if actual_fc != manifest["formal_conjectures_commit"]:
        raise RuntimeError("Formal Conjectures commit mismatch")
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    if manifest["lean_commit"] not in version:
        raise RuntimeError("Lean version mismatch")
    if sha256(formal / "lake-manifest.json") != manifest["lake_manifest_sha256"]:
        raise RuntimeError("Dependency manifest mismatch")
    packages = json.loads((formal / "lake-manifest.json").read_text())["packages"]
    package_pins = {}
    for package in packages:
        actual = subprocess.check_output(["git", "rev-parse", "HEAD"],
                    cwd=formal / ".lake/packages" / package["name"], text=True).strip()
        if actual != package["rev"]:
            raise RuntimeError("Package commit mismatch: " + package["name"])
        package_pins[package["name"]] = actual
    for module in manifest["modules"]:
        source = packet / "lean" / module["file"]
        if sha256(source) != module["sha256"]:
            raise RuntimeError("Source hash mismatch: " + module["file"])
        shutil.copyfile(source, work / module["file"])
    environment = os.environ.copy()
    environment["LEAN_PATH"] = str(work) + os.pathsep + environment.get("LEAN_PATH", "")
    records = []
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for module in manifest["modules"]:
        source = work / module["file"]
        words = source_words(source.read_text())
        forbidden = {w: words.count(w) for w in ["sorry", "admit", "axiom", "native_decide"]}
        command = [str(lean), "-j1", "-o", str(source.with_suffix(".olean")), str(source)]
        started = time.monotonic()
        timeout = False
        try:
            run = subprocess.run(command, cwd=work, env=environment, text=True,
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=900)
            output, exit_code = run.stdout, run.returncode
        except subprocess.TimeoutExpired as exc:
            timeout = True
            output = exc.stdout or b""
            if isinstance(output, bytes):
                output = output.decode("utf-8", errors="replace")
            exit_code = 124
        (results / (source.stem + ".log")).write_text(output)
        lists = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", output)
        axioms = sorted({a.strip() for group in lists for a in group.split(",") if a.strip()})
        declared_checks = len(re.findall(r"(?m)^#print axioms ", source.read_text()))
        printed_checks = len(lists) + output.count("does not depend on any axioms")
        passed = (exit_code == 0 and sha256(source) == module["sha256"] and
                  not any(forbidden.values()) and set(axioms) <= allowed and
                  declared_checks > 0 and printed_checks == declared_checks and
                  "sorryAx" not in output and ": warning:" not in output)
        record = {"module": source.stem, "source_sha256": module["sha256"],
                  "command": command, "cwd": str(work), "exit_code": exit_code,
                  "timeout": timeout, "seconds": round(time.monotonic() - started, 3),
                  "forbidden_tokens": forbidden, "printed_axioms": axioms,
                  "declared_axiom_checks": declared_checks,
                  "printed_axiom_checks": printed_checks, "success": passed}
        if passed:
            record["olean_sha256"] = sha256(source.with_suffix(".olean"))
        records.append(record)
        print(json.dumps(record), flush=True)
        print(output, end="", flush=True)
    receipt = {"kind": "research_helper_kernel_check",
               "evidence_commit": os.environ.get("GITHUB_SHA"),
               "timestamp_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
               "formal_conjectures_commit": actual_fc, "lean_version": version,
               "package_commits": package_pins,
               "lean_path": environment["LEAN_PATH"],
               "success": all(r["success"] for r in records),
               "root_target": "Erdos552.erdos_552.parts.ii",
               "full_target_proved": False, "official_checker_run": False,
               "canonical_acceptance": False, "modules": records}
    (results / "helper-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    return 0 if receipt["success"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
