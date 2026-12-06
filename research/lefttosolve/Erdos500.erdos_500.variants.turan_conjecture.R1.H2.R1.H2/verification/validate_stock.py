"""Validate a downloaded W390 stock Actions results directory, entirely offline."""

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath, PureWindowsPath
import re
import subprocess
import sys

STEP = "Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H2"
PARENT = STEP.rsplit(".", 1)[0]
ITEM = f"proofs/{STEP}.lean"
MODULE = "R_" + PARENT.replace(".", "_")
CHECKER = "72b0f97d0723ed9afd3ead352e4435c33091d7d7"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
# SHA-256 of the name/revision TSV generated from FORMAL's pinned lake-manifest.json.
PACKAGES = "d23474e306c993a380abb4d5c729962624d26a227944f257adb904365912ae1d"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
INPUT_BLOBS = {
    "tools/check.sh": "86418813a1ec40ac6f59c89920c7201c5788af1a",
    "tools/lint.py": "1de1860775096b64aa201a05483e73a5b8309d61",
    "tools/oma_stage.lean": "e0e6064c6c70e6e184a9186571a4a4131bfc128b",
    "tools/oma_audit.lean": "9015b86e89b0de2725b18088f46a3bdc330b3a7b",
    "data/catalog.json": "a9ce8999fa8f93813d0477e74a15f82f63133996",
    "reductions/Erdos500.erdos_500.variants.turan_conjecture.R1.lean": "ede40253cb2f972756e56689348b271482ae927d",
    f"reductions/{PARENT}.lean": "150353c688c29e9b982a757a21896730c6c98c3d",
}


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def validate_output(audit, check_log, full_log=None):
    """Check complete kernel output, using the full observer stream when available."""
    require(isinstance(audit, str), "kernel audit log must be text")
    audit_bytes = audit.encode("utf-8")
    if full_log is None:
        require(len(audit) < 6000 and len(audit_bytes) != 6000,
                "kernel log reaches the stock truncation boundary; completeness is unverified")
        full_log = audit
    else:
        # Bash truncates in characters in a UTF-8 locale, or in bytes in the C locale.
        # Python's stock verdict emitter retains the final 6000 characters afterwards.
        candidates = {full_log[-6000:]}
        byte_tail = full_log.encode("utf-8")[-6000:]
        try:
            candidates.add(byte_tail.decode("utf-8")[-6000:])
        except UnicodeDecodeError:
            pass
        require(audit in candidates, "stock verdict log differs from the full kernel output")
    output = check_log.decode("utf-8", errors="strict") + "\n" + full_log
    output = re.sub(r"\x1b\[[0-?]*[ -/]*[@-~]", "", output)
    require(not re.search(r"(?im)\b(?:warning|error|fatal)(?:\([^()\n]*\)|\[[^\]\n]*\])?:"
                          r"|\bsorryAx\b|failed to create thread", output),
            "checker or kernel log contains a diagnostic")
    display = full_log.replace("\r\n", "\n")
    markers = list(re.finditer(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", display))
    reports = list(re.finditer(r"(?m)^'OMA\.solution' (?:depends on axioms: \[([^\]]*)\]"
                               r"|does not depend on any axioms)[ \t]*$", display))
    require(len(markers) == 1, "missing or repeated kernel audit marker")
    require(len(reports) == 1 and reports[0].start() > markers[0].end(),
            "expected one OMA.solution axiom report after the kernel audit marker")
    axioms = {name.strip() for name in (reports[0][1] or "").split(",") if name.strip()}
    require(axioms <= ALLOWED, f"unapproved axioms: {sorted(axioms - ALLOWED)}")
    return axioms, {"check_log_bytes": len(check_log), "check_log_sha256": digest(check_log),
                    "kernel_log_chars": len(full_log), "kernel_log_bytes": len(full_log.encode("utf-8")),
                    "kernel_log_sha256": digest(full_log.encode("utf-8"))}


def observed_kernel(results, proof):
    messages = (results / "lean-messages.jsonl").read_bytes()
    diagnostics = (results / "lean-diagnostics.log").read_bytes()
    require(diagnostics.endswith(b"\n"), "incomplete kernel diagnostic capture")
    full_log = diagnostics[:-1].decode("utf-8")
    entries = [json.loads(line) for line in messages.decode("utf-8").splitlines() if line.strip()]
    require(all(isinstance(m, dict) and m.get("severity") == "information" and
                isinstance(m.get("data"), str) for m in entries),
            "raw Lean stream contains a compiler diagnostic or malformed record")
    marker = [m for m in entries if re.fullmatch(r"OMA_AUDIT_[0-9a-f]{32}", m["data"].strip())]
    report = [m for m in entries if m["data"].strip().startswith("'OMA.solution' ")]
    require(len(marker) == len(report) == 1 and entries.index(marker[0]) < entries.index(report[0]),
            "raw Lean stream must contain one marker followed by its theorem audit")
    # The stock checker appends a blank line, a root-bound type guard, a marker and the axiom audit.
    audit_line = proof.count(b"\n") + 4
    filename = marker[0].get("fileName", "")
    require(re.fullmatch(r"OMASubmission_[0-9]+\.lean", filename) and report[0].get("fileName") == filename,
            "raw audit does not name the stock checker's generated source file")
    for msg, line in [(marker[0], audit_line - 1), (report[0], audit_line)]:
        pos = msg.get("pos") or {}
        require(not msg.get("caption") and pos.get("line") == line and pos.get("column") == 0 and
                msg["data"].strip() in full_log, "raw and rendered Lean audit positions or text disagree")
    return full_log, {"messages_sha256": digest(messages), "diagnostics_sha256": digest(diagnostics)}


def check_toolchain(receipt, results, windows=False, macos=False):
    banner = (results / "lean-version.txt").read_bytes().decode("utf-8-sig").strip()
    machine = receipt.get("platform") or {}
    if windows:
        target = r"x86_64-w64-windows-gnu"
    elif macos:
        target = r"arm64-apple-darwin[0-9]+(?:\.[0-9]+)*"
    else:
        if machine:
            require(isinstance(machine, dict) and machine.get("sysname") == "Linux" and
                    machine.get("machine") in {"aarch64", "x86_64"}, "Linux stock platform mismatch")
        target = r"aarch64-unknown-linux-gnu" if machine.get("machine") == "aarch64" else r"x86_64-unknown-linux-gnu"
    version = rf"Lean \(version 4\.33\.1, {target}, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release\)"
    require(receipt["formal_conjectures"] == FORMAL and receipt["mathlib"] == MATHLIB and
            receipt["lean"].lstrip("\ufeff") == banner and re.fullmatch(version, banner),
            "checker or Lean toolchain mismatch")
    packages = (results / "packages.tsv").read_bytes()
    if windows:
        packages = packages.decode("utf-8-sig").replace("\r\n", "\n").encode("ascii")
    require(digest(packages) == PACKAGES, "package revisions mismatch")


def validate_fork(repo, head, base, proof):
    def git(*args):
        return subprocess.check_output(["git", "-C", str(repo), *args])

    require(all(re.fullmatch(r"[0-9a-f]{40}", s) for s in (head, base)), "expected full fork object IDs")
    header = git("cat-file", "-p", head).split(b"\n\n", 1)[0].splitlines()
    require([line[7:].decode() for line in header if line.startswith(b"parent ")] == [base],
            "fork commit must have exactly the specified upstream parent")
    changes = git("diff", "--no-ext-diff", "--no-renames", "--name-status", "-z", base, head, "--")
    require(changes == b"A\0" + ITEM.encode() + b"\0", "fork must add exactly the registered proof")
    entry = git("ls-tree", head, "--", ITEM).decode().split()
    require(entry[:2] == ["100644", "blob"] and git("cat-file", "blob", entry[2]) == proof,
            "fork proof mode or bytes differ from the checked file")
    check_paths = [*INPUT_BLOBS, "tools/step-disproofs-enabled"]
    rows = git("ls-tree", "-r", base, "--", *check_paths).decode().splitlines()
    actual = {name: entry.split()[2] for line in rows for entry, name in [line.split("\t", 1)]}
    expected = dict(INPUT_BLOBS)
    # The reviewed second catalogue changes no Erdős 500 row, metadata or prerequisite.
    if actual.get("data/catalog.json") == "9c9b1d20803851094031450fef9edfa7c1ff393a":
        expected["data/catalog.json"] = actual["data/catalog.json"]
    differences = [f"{path}: expected {expected.get(path, '<absent>')}, found {actual.get(path, '<absent>')}"
                   for path in check_paths if actual.get(path) != expected.get(path)]
    if differences:
        raise ValueError(f"upstream verification inputs changed at {base}: " + "; ".join(differences) +
                         ". Compare the changed checker, prerequisites or feature switch against upstream, "
                         "then refresh the validated fingerprints and rerun.")


def validate(args):
    def read(name):
        return (args.results / name).read_text(encoding="utf-8")
    receipt = json.loads(read("receipt.json"))
    proof = args.proof.read_bytes()
    windows = args.mode == "worker" and "canonical_base" in receipt
    macos = args.mode == "worker" and "worker" in receipt
    require(not (windows and macos), "ambiguous receipt format")
    if windows or macos:
        # Isolated Python excludes the script directory from sys.path.
        spec = importlib.util.spec_from_file_location("stock_platforms", Path(__file__).with_name("stock_platforms.py"))
        platforms = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(platforms)
        if windows:
            receipt = platforms.windows_receipt(receipt, args.results, proof, args.worker)
        else:
            metadata = getattr(args, "artifact_metadata", None)
            archive = getattr(args, "archive", None)
            require(metadata and archive, "macOS receipt requires its GitHub artifact metadata and ZIP to bind the run ID")
            receipt = platforms.macos_receipt(receipt, args.results, proof, args.worker, args.run_id,
                                              json.loads(metadata.read_bytes()), archive)
    raw = json.loads(read("verdict.json"))
    lint = json.loads(read("lint.json"))
    check_log = (args.results / "check.log").read_bytes()
    code = read("exit-code.txt").strip()
    require(type(receipt["exit_code"]) is int and receipt["exit_code"] == 0 and code == "0",
            f"stock checker exit {code}; verdict {raw.get('verdict')}: {raw.get('reason')}")
    require(raw == receipt["verdict"], "raw verdict differs from embedded verdict")
    fields = {"file": ITEM, "type": "step", "problem": STEP, "kind": "open", "polarity": "proof",
              "theorem": "OMA.solution", "imports": "OMAReductions." + MODULE, "errors": [],
              "target": "OMA." + MODULE + ".H2", "prerequisite": f"reductions/{PARENT}.lean",
              "needsReduction": PARENT}
    for verdict in (lint, raw):
        require(verdict["ok"] is True and all(verdict.get(k) == v for k, v in fields.items()),
                "official problem, prerequisite, target, or lint verdict mismatch")
    require(raw["verdict"] == "accepted" and raw["reason"] ==
            "kernel accepted; axioms within propext, Classical.choice, Quot.sound", "kernel verdict rejected")
    capture = {}
    full_log = None
    if windows or macos:
        full_log, capture = observed_kernel(args.results, proof)
    axioms, output_binding = validate_output(raw["log"], check_log, full_log)
    output_binding.update(capture)
    require(re.fullmatch(r"[0-9a-f]{40}", args.worker), "expected a full worker/workflow commit")
    bindings = (args.fork_repo, args.fork_head, args.fork_base)
    if args.mode == "worker":
        require(not any(bindings), "fork bindings require --mode clean-fork")
        require(not ({"workflow_commit", "submission_commit"} & receipt.keys()) and
                "worker_commit" in receipt, "receipt is not in worker stock format")
        require(receipt["worker_commit"] == args.worker, "worker commit mismatch")
        require(not (args.results / "fork-diff.tsv").exists(), "worker artifact contains a fork diff")
        binding = json.loads(read("assembly.json"))
        require(binding["sha256"] == digest(proof) and binding["proof"] == ITEM and
                binding["bytes"] == len(proof) and "W390Canonical" in binding["modules"],
                "worker assembly does not match the audited source file")
        checker = platforms.WINDOWS_BASE if windows else CHECKER
    else:
        require(all(bindings), "clean-fork mode requires --fork-repo, --fork-head and --fork-base")
        require("worker_commit" not in receipt and {"workflow_commit", "submission_commit"} <= receipt.keys(),
                "receipt is not in clean-fork stock format")
        require(receipt["workflow_commit"] == args.worker, "workflow commit mismatch")
        require(receipt["submission_commit"] == args.fork_head, "submission commit mismatch")
        require((args.results / "fork-diff.tsv").read_bytes() == f"A\t{ITEM}\n".encode(),
                "raw fork-diff.tsv must contain exactly one addition for the registered proof")
        checker = args.fork_base
    require(receipt["checker"] == checker, f"checker mismatch: expected {checker}, found {receipt['checker']}")
    if args.mode == "clean-fork" or ("memory_scope" in receipt and not windows):
        scope = read("memory-scope.txt").strip()
        require(receipt.get("memory_scope") == scope and
                scope in {"MemoryMax=6G MemorySwapMax=0", "Default hosted runner limit"},
                "recorded memory scope differs from the workflow log")
    require(receipt["run"] == f"https://github.com/tharunekam/math-work/actions/runs/{args.run_id}", "Actions run mismatch")
    check_toolchain(receipt, args.results, windows=windows, macos=macos)
    cmd = receipt["command"]
    require(isinstance(cmd, list) and len(cmd) == 4 and cmd[:3] == ["bash", "tools/check.sh", ITEM]
            and isinstance(cmd[3], str), "stock checker command mismatch")
    output_path = PureWindowsPath(cmd[3]) if windows else PurePosixPath(cmd[3])
    require(output_path.is_absolute() and ".." not in output_path.parts and
            output_path.parts[-2:] == ("results", "verdict.json"), "stock checker verdict path mismatch")
    sha = digest(proof)
    require(receipt["proof_path"] == ITEM and receipt["proof_sha256"] == sha and
            type(receipt["bytes"]) is int and receipt["bytes"] == len(proof), "candidate bytes or path mismatch")
    if not windows and not macos:
        require(read("candidate.sha256").strip() == f"{sha}  checker/{ITEM}", "candidate checksum mismatch")
    if args.mode == "clean-fork":
        validate_fork(*bindings, proof)
    return {"mode": args.mode, "run": receipt["run"], "worker": args.worker, "checked_path": ITEM,
            "sha256": sha, "axioms": sorted(axioms), "checker": checker, "fork_head": args.fork_head,
            "output": output_binding, **({"windows_staging": receipt["windows_staging"]} if windows else {})}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results", type=Path)
    parser.add_argument("--mode", choices=["worker", "clean-fork"], required=True)
    parser.add_argument("--proof", type=Path, required=True)
    parser.add_argument("--worker", required=True)
    parser.add_argument("--run-id", required=True, type=int)
    parser.add_argument("--artifact-metadata", type=Path, help="GitHub artifact API metadata for a macOS worker run")
    parser.add_argument("--archive", type=Path, help="Original macOS Actions ZIP")
    parser.add_argument("--fork-repo", type=Path)
    parser.add_argument("--fork-head")
    parser.add_argument("--fork-base")
    try:
        print(json.dumps(validate(parser.parse_args()), sort_keys=True))
    except (ValueError, KeyError, TypeError, OSError, subprocess.CalledProcessError) as err:
        print(f"W390 receipt rejected: {err}", file=sys.stderr)
        sys.exit(1)
