#!/usr/bin/env python3
"""Verify the complete fresh w20 checker artifact without extracting files."""
import argparse
import base64
import hashlib
import io
import json
from pathlib import Path
import re
import sys
import zipfile

def need(condition, message):
    if not condition:
        raise ValueError(message)

def sha256(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--expected", type=Path)
    p.add_argument("--expected-json")
    p.add_argument("--archive", type=Path)
    p.add_argument("--base64-stdin", action="store_true")
    p.add_argument("--archive-sha256", required=True)
    args = p.parse_args()
    expected = json.loads(args.expected_json) if args.expected_json else json.loads(args.expected.read_text())
    if args.base64_stdin:
        if sys.stdin.isatty():
            import termios
            a = termios.tcgetattr(0)
            a[3] &= ~termios.ECHO
            termios.tcsetattr(0, termios.TCSANOW, a)
            print("READY", flush=True)
        lines = []
        for line in sys.stdin:
            if line.strip() == "END_W20":
                break
            lines.append(line.strip())
        data = base64.b64decode("".join(lines), validate=True)
    else:
        data = args.archive.read_bytes()
    need(sha256(data) == args.archive_sha256, "archive digest differs from job-log header")
    z = zipfile.ZipFile(io.BytesIO(data))
    names = z.namelist()
    need(len(names) == len(set(names)), "duplicate archive member")
    need(all(not n.startswith("/") and ".." not in Path(n).parts for n in names), "unsafe archive path")
    need(sum(v.file_size for v in z.infolist()) < 64 * 1024 * 1024, "unexpected receipt size")
    sums = {}
    for line in z.read("SHA256SUMS").decode().splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        need(match is not None, "invalid checksum record")
        need(match[2] not in sums, "duplicate checksum record")
        sums[match[2]] = match[1]
    need(set(sums) == set(names) - {"SHA256SUMS"}, "archive and checksum member sets differ")
    for name, digest in sums.items():
        need(sha256(z.read(name)) == digest, "member checksum mismatch: " + name)
    def obj(name):
        return json.loads(z.read(name))
    result = obj("result.json")
    request = obj("request.json")
    verdict = obj("verdict.json")
    invocation = obj("official-check.invocation.json")
    proof = z.read("proof.lean")
    need(result["official_checked"] is True and result["status"] == "official_checked", "fresh driver did not confirm acceptance")
    need(result["evidence_commit"] == expected["evidence_commit"] == result["github_sha"], "wrong evidence commit")
    need(str(result["github_run_id"]) == str(expected["run_id"]), "wrong fresh workflow run")
    need(result["submission_commit"] == expected["submission_commit"], "wrong checked fork commit")
    need(result["checker_commit"] == expected["canonical_base"], "wrong canonical checker pin")
    need(result["formal_commit"] == expected["formal_commit"], "wrong Formal Conjectures pin")
    need(request == expected["request"], "archived request differs from immutable reviewed request")
    need(sha256(z.read("driver.py")) == expected["driver_sha256"], "archived driver differs")
    need(sha256(z.read("resource_scope.py")) == expected["resource_scope_sha256"], "resource observer differs")
    need(sha256(z.read("workflow.yml")) == expected["workflow_sha256"], "archived workflow differs")
    need(len(proof) == expected["proof"]["bytes"], "proof byte count differs")
    need(sha256(proof) == expected["proof"]["sha256"], "proof SHA-256 differs")
    need(blob(proof) == expected["proof"]["git_blob"], "proof Git blob differs")
    need(invocation["exit_code"] == result["official_checker_exit_code"] == 0 and not invocation["timed_out"], "checker did not exit cleanly")
    need(invocation["argv"][:3] == ["bash", "tools/check.sh", expected["proof"]["canonical_file"]], "wrong actual checker command")
    need(verdict["verdict"] == "accepted" and verdict["reason"] == "kernel accepted; axioms within propext, Classical.choice, Quot.sound", "raw canonical verdict is not accepted")
    for k, v in request["expected_lint"].items():
        need(verdict.get(k) == v, "raw verdict signature mismatch: " + k)
    need(verdict["ok"] is True and verdict["errors"] == [], "raw lint errors present")
    need(sha256(z.read("verdict.json")) == result["verdict_sha256"], "raw verdict hash differs")
    marks = list(re.finditer(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", verdict["log"]))
    need(bool(marks), "missing nonce-bound axiom report")
    tail = verdict["log"][marks[-1].end():].strip()
    match = re.fullmatch(r"'OMA\.solution' depends on axioms: \[([^]]*)\]", tail)
    need(match is not None, "unexpected final axiom report")
    axioms = sorted(s.strip() for s in match[1].split(",") if s.strip())
    need(axioms == sorted(["propext", "Classical.choice", "Quot.sound"]) == sorted(result["axioms"]), "axiom audit differs")
    need(z.read("official-check.stdout.log") == b"" and z.read("official-check.stderr.log") == b"", "checker stdout/stderr is nonempty")
    warnings = len(re.findall(r"(?m)\bwarning:", verdict["log"]))
    need(warnings == 0, "Lean warning in canonical verdict")
    before = obj("checker-before.json")
    need(before == obj("checker-after.json") == obj("canonical-checker-inputs.json"), "canonical checker bytes changed")
    need({v["path"]: v for v in before} == {v["path"]: v for v in expected["trusted"]}, "checker identity differs from accepted manifest")
    source = {v["path"]: v for v in obj("source-inputs.json")}
    need(source.pop(expected["proof"]["canonical_file"]) == {"path": expected["proof"]["canonical_file"], "bytes": len(proof), "git_blob": blob(proof), "sha256": sha256(proof)}, "proof source receipt differs")
    need(source == {v["path"]: v for v in expected["prerequisites"]}, "canonical source ancestors differ")
    for item in expected["prerequisites"]:
        raw = z.read("canonical-inputs/" + item["path"])
        need(sha256(raw) == item["sha256"] and blob(raw) == item["git_blob"], "archived ancestor differs: " + item["path"])
    runtime = obj("runtime-before.json")
    need(runtime == obj("runtime-after.json") and runtime["formal_commit"] == expected["formal_commit"], "runtime changed")
    need(runtime["packages"]["mathlib"] == expected["mathlib_commit"], "wrong Mathlib pin")
    tree = obj("clean-submission-tree.json")
    need(tree == result["clean_submission_tree"], "tree receipt and result differ")
    need(tree["commit"] == expected["submission_commit"] and tree["parent"] == expected["canonical_base"] and tree["tree"] == expected["submission_tree"], "wrong exact committed tree")
    need(tree["only_change"] == {"path": expected["proof"]["canonical_file"], "status": "A", "blob": expected["proof"]["git_blob"]}, "submission contains unexpected changes")
    need(tree["checked_actual_fork_commit"] is True, "fresh run did not check actual fork checkout")
    scope = obj("official-resource-scope.json")
    need(scope["systemd_scope_applied"] is True and scope["memory_max"] == "6G" and scope["memory_swap_max"] == 0, "original production resource scope missing")
    policy = obj("production-base-policy.json")
    need(policy["optional_problem_overlay"] is False and policy["oma_reductions_prebuilt"] is False and policy["proof_prebuilt"] is False, "unexpected prebuild")
    need(policy["required_public_modules"] == ["FormalConjecturesUtil", "FormalConjecturesForMathlib"], "wrong required base cache")
    compiler = obj("compiler.json")
    need("version 4.33.1" in compiler["version"] and expected["lean_commit"] in compiler["version"], "Lean identity differs")
    samples = [json.loads(line) for line in z.read("official-check.resources.jsonl").decode().splitlines()]
    peaks = [int(s["memory_peak"]) for s in samples if str(s.get("memory_peak", "")).isdigit()]
    report = {"artifact_integrity_passed": True, "archive_sha256": sha256(data), "archive_bytes": len(data),
              "members_verified": len(sums), "evidence_commit": expected["evidence_commit"],
              "workflow_run": expected["run_id"], "submission_commit": expected["submission_commit"],
              "canonical_checker_commit": expected["canonical_base"], "proof_sha256": sha256(proof),
              "proof_git_blob": blob(proof), "proof_bytes": len(proof), "official_verdict": verdict["verdict"],
              "exit_code": invocation["exit_code"], "elapsed_seconds": invocation["elapsed_seconds"],
              "lean_version": compiler["version"], "axioms": axioms, "warnings": warnings,
              "observed_memory_peak": max(peaks) if peaks else None, "upstream_pr_or_merge_claimed": False}
    keep = ["result.json", "verdict.json", "official-check.invocation.json", "clean-submission-tree.json",
            "compiler.json", "runtime-before.json", "runtime-after.json", "checker-before.json",
            "checker-after.json", "canonical-checker-inputs.json", "source-inputs.json",
            "official-resource-scope.json", "production-base-policy.json", "SHA256SUMS"]
    print(json.dumps({"report": report, "raw_files": {n: z.read(n).decode() for n in keep}}))
    return 0

if __name__ == "__main__":
    sys.exit(main())
