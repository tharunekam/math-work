#!/usr/bin/env python3
"""Reconcile a fresh two-file stock artifact against its frozen request and driver.

Standard library only. Inputs and extracted artifact members are never changed.
Success reconciles archived evidence; this program does not execute Lean or Git.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shlex
import sys

CHECKERS = {
    "tools/check.sh": "84414348e06261a37e47ac0973cc387e8e8ec182",
    "tools/oma_stage.lean": "e0e6064c6c70e6e184a9186571a4a4131bfc128b",
    "tools/lint.py": "1de1860775096b64aa201a05483e73a5b8309d61",
    "tools/proof_checkout.py": "a76434322d636a059bee6892d474ebcd23d03242",
    "tools/oma_guard.lean": "b706f59bb5a3532a0bbff16dc0ca4003d4095aa2",
}
CHECKER_SHA256 = {
    "tools/check.sh": "8ef391e77a1382cbb5089ff726b5632add236bfc97e76b48f471bd4329cffa98",
    "tools/oma_stage.lean": "ccf2bd27bc87570ee91426abbac757757239c7a3087beacadca12d784c4610f4",
    "tools/lint.py": "177a1cef5ed2f5dee19bd66cac0d1c0d11e73b1f4c05aa939248cfd7462f9d0f",
    "tools/proof_checkout.py": "138598dcd3775f86855808a73f195787438758b8ad52289a773706e3bde853b1",
    "tools/oma_guard.lean": "026b6e1bdd86b2653ee7ab580fd74037478e3eadae20ccc4942900ce3b9e2d8f",
}
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
FORMAL_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB_COMMIT = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DIAGNOSTIC = re.compile(r"(?im)^(?:[^\n]*:\d+:\d+:\s*)?(?:warning|error):")


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git_hash(kind, data):
    return hashlib.sha1(kind.encode() + b" " + str(len(data)).encode() + b"\0" + data).hexdigest()


def read_json(path):
    return json.loads(path.read_bytes())


def text(path):
    return path.read_bytes().decode("utf-8")


def commit_id(value, label):
    need(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value), "Invalid or unfilled " + label)
    return value


def inventory(root):
    members = {}
    for path in sorted(root.rglob("*")):
        need(not path.is_symlink(), "Symlink artifact member: " + str(path))
        if path.is_file():
            data = path.read_bytes()
            members[path.relative_to(root).as_posix()] = {"sha256": sha256(data), "bytes": len(data)}
    need(bool(members), "Artifact directory is empty")
    return members


def driver_rows(driver, request):
    rows = [shlex.split(line, comments=True) for line in driver.splitlines()
            if re.match(r"^\s*verify\s+", line)]
    need(len(rows) == 2, "Driver must contain exactly two verify call rows")
    expected = []
    for i, row in enumerate(rows):
        need(len(row) == 9 and row[:2] == ["verify", str(i + 1)], "Malformed driver verify row")
        _, _, path, blob, digest, module, theorem, variable, target = row
        env = ["REDUCTION_COMMIT", "PROOF_COMMIT"][i]
        need(variable in ("$" + env, "${" + env + "}"), "Unexpected verify commit variable")
        file = request["files"][i]
        need((path, blob, digest) == (file["path"], file["git_blob"], file["sha256"]),
             "Driver/request source disagreement at file " + str(i + 1))
        need(re.fullmatch(r"(reductions|proofs)/[A-Za-z0-9_.]+\.lean", path), "Invalid source path")
        need(re.fullmatch(r"[0-9a-f]{40}", blob) and re.fullmatch(r"[0-9a-f]{64}", digest), "Invalid source digest")
        for key, value in (("module", module), ("theorem", theorem), ("name", theorem), ("target", target)):
            if key in file:
                need(file[key] == value, "Per-file request/driver disagreement: " + key)
        expected.append(dict(path=path, git_blob=blob, sha256=digest, module=module, theorem=theorem, target=target))
    need(expected[0]["path"].startswith("reductions/") and expected[1]["path"].startswith("proofs/"),
         "Expected reduction then child proof")
    return expected


def audit_log(log, theorem):
    need(isinstance(log, str) and not DIAGNOSTIC.search(log), "Verdict contains warnings or errors")
    markers = list(re.finditer(r"(?m)^OMA_AUDIT_[0-9a-f]{32}\r?$", log))
    need(len(markers) == 1, "Expected exactly one nonce-linked final axiom audit")
    marker = markers[0]
    prefix = [line.strip() for line in log[:marker.start()].splitlines() if line.strip()]
    need(prefix and prefix[-1] == "OMA guard: ok" and prefix.count("OMA guard: ok") == 1,
         "Missing unique current statement-guard success immediately before nonce")
    final = " ".join(log[marker.end():].split())
    pattern = re.escape("'" + theorem + "'") + r" (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
    match = re.fullmatch(pattern, final)
    need(match is not None, "Final nonce-linked report does not match the exact theorem")
    axioms = {a.strip() for a in (match[1] or "").split(",") if a.strip()}
    need(axioms <= ALLOWED_AXIOMS, "Forbidden axioms: " + ", ".join(sorted(axioms - ALLOWED_AXIOMS)))
    return marker.group().strip(), sorted(axioms)


def reconcile(root, frozen_request, frozen_driver, report):
    request_bytes = frozen_request.read_bytes()
    driver_bytes = frozen_driver.read_bytes()
    request = json.loads(request_bytes)
    report["request_sha256"] = sha256(request_bytes)
    report["driver_sha256"] = sha256(driver_bytes)
    # Check this first so a historical receipt cannot masquerade as a current
    # acceptance merely because its old verdict says "accepted".
    pin_path = root / "checker-pins.json"
    need(pin_path.is_file(), "Missing checker-pins.json: current five-file/oma_guard evidence is absent")
    pins = read_json(pin_path)
    need(request.get("checker_blobs") == CHECKERS, "Frozen request does not pin the five current checker files")
    need(pins.get("passed") is True, "Checker-pin receipt did not pass")
    rows = pins.get("files", [])
    need(isinstance(rows, list) and len(rows) == 5, "Checker-pin receipt must have exactly five entries")
    need({r.get("path") for r in rows} == set(CHECKERS), "Missing, duplicate, or unexpected checker pin")
    for row in rows:
        path = row["path"]
        need(row.get("expected_blob") == row.get("git_blob") == row.get("raw_blob") == CHECKERS[path],
             "Checker raw/Git/expected blob mismatch: " + path)
        need(row.get("sha256") == CHECKER_SHA256[path], "Checker raw SHA256 mismatch: " + path)
    need((root / "request.json").read_bytes() == request_bytes, "Archived request differs byte-for-byte from frozen request")
    base, first, head = [commit_id(request.get(key), key) for key in ("base", "reduction_commit", "proof_commit")]
    need(pins.get("base") == base, "Checker-pin base differs from frozen request")
    need(request.get("formal_commit") == FORMAL_COMMIT and request.get("mathlib_commit") == MATHLIB_COMMIT,
         "Unexpected Formal Conjectures or Mathlib pin")
    need(request.get("lean_commit", LEAN_COMMIT) == LEAN_COMMIT, "Unexpected compiler pin in request")
    version = text(root / "lean-version.txt").strip()
    need(re.fullmatch(r"Lean \(version 4\.33\.1, [^,\r\n]+, commit " + LEAN_COMMIT + r", Release\)", version),
         "Lean version/commit is not the exact pinned 4.33.1 compiler")
    tree_rows = re.findall(r"(?m)^\d+ blob ([0-9a-f]{40})\t([^\r\n]+)\r?$", text(root / "checker-tree.txt"))
    for path, digest in CHECKERS.items():
        need([h for h, p in tree_rows if p == path] == [digest], "Checker tree does not bind " + path)
    need(isinstance(request.get("files"), list) and len(request["files"]) == 2, "Frozen request must name exactly two files")
    expected = driver_rows(driver_bytes.decode("utf-8"), request)
    report.update(base=base, reduction_commit=first, proof_commit=head, lean_version=version,
                  checker_pins_verified=True, request_bytes_identical=True)
    report["files"] = []
    nonces = set()
    for i, spec in enumerate(expected):
        folder = root / ("file-" + str(i + 1))
        commit, parent = [(first, base), (head, first)][i]
        source = (folder / "source.lean").read_bytes()
        need(text(folder / "source-path.txt").strip() == spec["path"], "Archived source path mismatch")
        need(git_hash("blob", source) == spec["git_blob"] and sha256(source) == spec["sha256"], "Archived source byte mismatch")
        need(0 < len(source) <= 524288, "Source violates the official byte-size bound")
        file = request["files"][i]
        for key, value in (("commit", commit), ("parent", parent), ("size", len(source))):
            if key in file:
                need(file[key] == value, "Per-file request chain/size mismatch: " + key)
        need(text(folder / "commit.txt").strip() == commit and text(folder / "parent.txt").strip() == parent,
             "Archived commit or parent differs from exact ordered chain")
        obj = (folder / "commit-object.txt").read_bytes()
        need(git_hash("commit", obj) == commit, "Archived commit object hash mismatch")
        parents = [line[7:].decode("ascii") for line in obj.split(b"\n\n", 1)[0].splitlines() if line.startswith(b"parent ")]
        need(parents == [parent], "Commit object does not have exactly the required parent")
        for name, value in (("source.git-blob", spec["git_blob"]), ("source.sha256", spec["sha256"])):
            if (folder / name).exists():
                need(text(folder / name).split()[0] == value, "Archived source digest receipt mismatch: " + name)
        need(text(folder / "exit-code.txt").strip() == "0", "Stock checker exit code is not zero")
        command = text(folder / "command.txt").strip()
        argv = shlex.split(command)
        need(len(argv) == 5 and argv[0].startswith("OMA_FC=") and len(argv[0]) > len("OMA_FC=")
             and argv[1:4] == ["bash", "tools/check.sh", spec["path"]]
             and argv[4].replace("\\", "/").endswith("/file-" + str(i + 1) + "/verdict.json"),
             "Archived command is not the exact full invocation of unmodified tools/check.sh")
        verdict = read_json(folder / "verdict.json")
        need(verdict.get("ok") is True and verdict.get("verdict") == "accepted" and verdict.get("errors") == [],
             "Missing clean accepted stock verdict")
        need(verdict.get("reason") == "kernel accepted; axioms within propext, Classical.choice, Quot.sound", "Unexpected acceptance reason")
        need([verdict.get(k) for k in ("file", "imports", "theorem", "target")] ==
             [spec[k] for k in ("path", "module", "theorem", "target")], "Verdict identity disagrees with frozen driver")
        need(verdict.get("type") == ["reduction", "step"][i], "Wrong verdict type")
        if i == 0:
            hypotheses = verdict.get("hypotheses")
            need(isinstance(hypotheses, list) and len(hypotheses) == 2
                 and all(isinstance(h, str) and h.strip() for h in hypotheses), "Reduction must have exactly two hypotheses")
        for log_name in ("stdout.log", "stderr.log"):
            need(not DIAGNOSTIC.search(text(folder / log_name)), "Warnings/errors in " + log_name)
        nonce, axioms = audit_log(verdict.get("log"), spec["theorem"])
        need(nonce not in nonces, "Two files reuse the same audit nonce")
        nonces.add(nonce)
        report["files"].append(dict(spec, commit=commit, parent=parent, bytes=len(source),
                                    verdict="accepted", guard="ok", audit_nonce=nonce, axioms=axioms,
                                    command=command, commit_object_rehashed=True))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact_dir", type=Path)
    parser.add_argument("request_json", type=Path)
    parser.add_argument("driver_check_sh", type=Path)
    parser.add_argument("--output", type=Path, help="Also write the compact report outside the artifact directory")
    args = parser.parse_args()
    report = {"schema": "two-file-current-stock-reconciliation-v1", "passed": False,
              "artifact_dir": str(args.artifact_dir.resolve()),
              "scope": "Receipt reconciliation; no Lean/Git reexecution. Guard position and nonce authentication are enforced by the pinned stock checker."}
    try:
        root = args.artifact_dir.resolve(strict=True)
        need(root.is_dir(), "Artifact input is not a directory")
        need(not args.output or not args.output.resolve().is_relative_to(root), "Output must be outside the original artifact")
        report["artifact_members"] = inventory(root)
        reconcile(root, args.request_json, args.driver_check_sh, report)
        report["passed"] = True
    except (OSError, ValueError, KeyError, TypeError, IndexError, UnicodeError) as exc:
        report["error"] = str(exc)
    encoded = json.dumps(report, sort_keys=True, separators=(",", ":")) + "\n"
    if args.output:
        # Never write into the evidence directory, including on failure.
        if args.output.resolve().is_relative_to(args.artifact_dir.resolve()):
            print(encoded, end="")
            return 2
        args.output.write_text(encoded, encoding="utf-8")
    print(encoded, end="")
    return 0 if report["passed"] else 2


if __name__ == "__main__":
    sys.exit(main())
