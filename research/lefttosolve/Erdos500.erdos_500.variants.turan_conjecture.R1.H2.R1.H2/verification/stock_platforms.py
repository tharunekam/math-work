"""Authenticate the native Windows and macOS W390 worker receipt formats."""

import hashlib
import json
from pathlib import Path, PurePosixPath, PureWindowsPath
import re
import zipfile


ITEM = "proofs/Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1.H2.lean"
WINDOWS_BASE = "260fbde34199a7986dcd064a35a76cee9e7cf80b"
_WINDOWS_CHECKER_BLOB = "86418813a1ec40ac6f59c89920c7201c5788af1a"
_WINDOWS_CHECKER_SHA256 = "28dd2e8934f27c1029a5b8a24637c8c8082c22171a6688e9ca36c373f9854fcf"
_WINDOWS_ADAPTER_SHA256 = "dd850da7c8f3f5da7355c4ee3038c4a99a6b48d6779f71c4b3725f832f9a6dcd"
_WINDOWS_ADAPTER_CASES = (
    "isolated_utf8", "unicode_lf", "binary_untouched", "binary_stdin",
    "text_stdin_lf_policy", "command_argv", "exit_status", "script_mode",
)


def _require(test, message):
    if not test:
        raise ValueError(message)


def _windows_object_oid(kind, content):
    header = kind.encode("ascii") + b" " + str(len(content)).encode("ascii") + b"\0"
    return hashlib.sha1(header + content).hexdigest()


def _windows_git_line(results, name):
    content = (results / name).read_bytes()
    match = re.fullmatch(rb"([0-9a-f]{40})\r?\n", content)
    _require(match is not None, f"Invalid Git object record in {name}")
    return match.group(1).decode("ascii")


def windows_receipt(receipt, results, proof, worker):
    """Check Windows-specific evidence and return a copy for common stock validation.

    The caller checks provenance, the assembly, standard toolchain pins, canonical
    lint/axiom fields, command and complete compiler output. The staging information
    binds the runner's raw commit and sole parent. The immutable workflow checks
    the one-file diff and the proof blob in the staged tree.
    """
    results = Path(results)
    _require(isinstance(receipt, dict) and isinstance(proof, bytes),
                     "Expected a Windows receipt and exact proof bytes")
    _require(isinstance(worker, str) and re.fullmatch(r"[0-9a-f]{40}", worker)
                     and receipt.get("worker_commit") == worker, "Windows worker mismatch")
    _require(not {"workflow_commit", "submission_commit", "checker", "bytes"} & receipt.keys(),
                     "Ambiguous Windows stock receipt shape")
    _require(receipt.get("canonical_base") == WINDOWS_BASE, "Wrong Windows staging base")
    _require(receipt.get("proof_path") == str(PureWindowsPath(ITEM)),
                     "Wrong native Windows proof path")
    proof_sha = hashlib.sha256(proof).hexdigest()
    proof_oid = _windows_object_oid("blob", proof)
    _require(type(receipt.get("proof_bytes")) is int
                     and receipt["proof_bytes"] == len(proof)
                     and receipt.get("proof_git_blob") == proof_oid
                     and receipt.get("proof_sha256") == proof_sha,
                     "Windows proof identity mismatch")
    checksum = (results / "candidate.sha256").read_bytes()
    expected_name = ("checker/" + ITEM).encode("ascii")
    _require(re.fullmatch(proof_sha.encode("ascii") + rb" [ *]"
                                  + re.escape(expected_name) + rb"\r?\n", checksum),
                     "Windows checksum file does not identify the single proof")
    _require(receipt.get("checker_blob") == _WINDOWS_CHECKER_BLOB
                     and _windows_git_line(results, "checker-blob.txt") == _WINDOWS_CHECKER_BLOB
                     and receipt.get("checker_sha256") == _WINDOWS_CHECKER_SHA256,
                     "Windows stock checker identity mismatch")
    machine = receipt.get("platform")
    _require(isinstance(machine, dict) and machine.get("system") == "Windows"
                     and machine.get("machine") in {"AMD64", "x86_64"}
                     and isinstance(machine.get("version"), str) and machine["version"],
                     "Invalid Windows stock platform")
    _require(receipt.get("memory_scope") == "Default native Windows hosted runner limits",
                     "Invalid Windows stock memory scope")

    adapter = json.loads((results / "adapter-tests.json").read_bytes().decode("utf-8-sig"))
    _require(isinstance(adapter, dict) and adapter == receipt.get("python_adapter_tests")
                     and adapter.get("platform") == "win32"
                     and adapter.get("passed") == list(_WINDOWS_ADAPTER_CASES)
                     and type(adapter.get("adapter_bytes")) is int and adapter["adapter_bytes"] == 1655
                     and adapter.get("adapter_sha256") == _WINDOWS_ADAPTER_SHA256
                     and receipt.get("python_adapter_sha256") == _WINDOWS_ADAPTER_SHA256,
                     "Windows adapter identity or eight-case result mismatch")
    python = receipt.get("python")
    _require(isinstance(python, str) and python
                     and isinstance(adapter.get("python"), str)
                     and adapter["python"].split(maxsplit=1)[:1] == [python],
                     "Windows adapter and stock interpreter versions differ")

    raw_commit = (results / "candidate-commit.txt").read_bytes()
    commit_oid = _windows_object_oid("commit", raw_commit)
    _require(receipt.get("checked_commit") == commit_oid
                     and _windows_git_line(results, "candidate-commit.sha") == commit_oid,
                     "Windows raw candidate commit identity mismatch")
    header, separator, _message = raw_commit.partition(b"\n\n")
    headers = header.splitlines()
    trees = [line[5:] for line in headers if line.startswith(b"tree ")]
    parents = [line[7:] for line in headers if line.startswith(b"parent ")]
    _require(separator and len(trees) == 1 and re.fullmatch(rb"[0-9a-f]{40}", trees[0])
             and parents == [WINDOWS_BASE.encode("ascii")], "Windows staging commit must have one tree and exactly the canonical parent")
    staged_tree = trees[0].decode("ascii")
    normalized = dict(receipt)
    normalized.update(checker=WINDOWS_BASE, bytes=len(proof), proof_path=ITEM)
    normalized["windows_staging"] = {
        "checked_commit": commit_oid,
        "parent": WINDOWS_BASE,
        "tree": staged_tree,
        "proof_git_blob": proof_oid,
        "raw_commit_sha256": hashlib.sha256(raw_commit).hexdigest(),
        "raw_commit_bytes": len(raw_commit),
        "one_file_diff_evidence": "worker workflow checked staged files and parent-to-head diff",
    }
    return normalized


MACOS_LEAN = (
    "Lean (version 4.33.1, arm64-apple-darwin24.6.0, "
    "commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"
)
MACOS_OUTPUTS = {
    "assembly.json", "check.log", "exit-code.txt", "lean-diagnostics.log",
    "lean-messages.jsonl", "lean-version.txt", "lint.json", "packages.tsv",
    "receipt.json", "verdict.json",
}


def _archived_outputs(archive, results, size, expected_digest):
    """Bind the named files to one verified open archive without extracting members."""
    capture = {}
    with Path(archive).open("rb") as stream:
        digest = hashlib.sha256()
        while block := stream.read(1024 * 1024):
            digest.update(block)
        _require(stream.tell() == size and digest.hexdigest() == expected_digest,
                 "macOS archive size or SHA-256 mismatch")
        stream.seek(0)
        with zipfile.ZipFile(stream) as bundle:
            members = {}
            for info in bundle.infolist():
                name = info.orig_filename
                path = PurePosixPath(name)
                _require(name and "\0" not in name and "\\" not in name
                         and not path.is_absolute() and not PureWindowsPath(name).drive
                         and ".." not in path.parts, "unsafe macOS archive member name")
                if name in MACOS_OUTPUTS:
                    _require(name not in members and not info.is_dir(),
                             f"duplicate or invalid macOS archive member {name}")
                    members[name] = info
            _require(members.keys() == MACOS_OUTPUTS, "missing macOS archive outputs")
            for name, info in members.items():
                local = results / name
                _require(local.stat().st_size == info.file_size, f"wrong size for {name}")
                retained = bytearray() if name in {"assembly.json", "receipt.json"} else None
                with bundle.open(info) as archived, local.open("rb") as checked:
                    while block := archived.read(64 * 1024):
                        _require(checked.read(len(block)) == block, f"archive differs from {name}")
                        if retained is not None:
                            retained.extend(block)
                    _require(not checked.read(1), f"archive differs from {name}")
                if retained is not None:
                    capture[name] = json.loads(retained.decode("utf-8"))
    return capture


def macos_receipt(receipt, results, proof, worker, run_id, artifact_metadata, archive):
    """Return the normalized worker record after binding the GitHub artifact and proof."""
    _require(isinstance(worker, str) and re.fullmatch(r"[0-9a-f]{40}", worker)
             and type(run_id) is int and run_id > 0, "invalid macOS worker or run")
    metadata = artifact_metadata
    run = metadata["workflow_run"]
    number = metadata["id"]
    _require(type(number) is int and number > 0 and
             metadata["url"] ==
             f"https://api.github.com/repos/tharunekam/math-work/actions/artifacts/{number}",
             "unexpected macOS artifact repository or ID")
    _require(type(run["id"]) is int and run["id"] == run_id and run["head_sha"] == worker
             and run["head_branch"] == "research/math-fleet/w390"
             and re.fullmatch(rf"w390-arm64-{worker}-[1-9][0-9]*", metadata["name"]),
             "macOS artifact run, worker, branch or name mismatch")
    digest = re.fullmatch(r"sha256:([0-9a-f]{64})", metadata["digest"])
    size = metadata["size_in_bytes"]
    _require(digest and type(size) is int and size > 0, "missing macOS archive size or digest")
    capture = _archived_outputs(archive, Path(results), size, digest.group(1))
    actual = capture["receipt.json"]
    _require(json.dumps(actual, sort_keys=True) == json.dumps(receipt, sort_keys=True),
             "supplied macOS receipt differs from the archive")
    _require(actual["worker"] == worker and actual["lean"] == MACOS_LEAN
             and isinstance(actual["platform"], str) and actual["platform"].startswith("macOS-")
             and "arm64" in actual["platform"].split("-"), "macOS worker or toolchain mismatch")
    command = actual["command"]
    _require(isinstance(command, list) and len(command) == 4
             and command[:3] == ["bash", "tools/check.sh", ITEM]
             and isinstance(command[3], str), "unexpected macOS stock checker command")
    output = PurePosixPath(command[3])
    _require(output.is_absolute() and ".." not in output.parts
             and output.parts[-2:] == ("results", "verdict.json"), "wrong macOS verdict path")
    proof_hash = hashlib.sha256(proof).hexdigest()
    assembly = capture["assembly.json"]
    _require(actual["sha256"] == assembly["sha256"] == proof_hash
             and type(actual["bytes"]) is int and type(assembly["bytes"]) is int
             and actual["bytes"] == assembly["bytes"] == len(proof)
             and assembly["proof"] == ITEM, "macOS receipt, assembly or proof mismatch")
    return {
        "worker_commit": actual["worker"], "checker": actual["checker"],
        "formal_conjectures": actual["formal"], "mathlib": actual["mathlib"],
        "proof_path": ITEM, "proof_sha256": proof_hash, "bytes": actual["bytes"],
        "command": command, "run": f"https://github.com/tharunekam/math-work/actions/runs/{run_id}",
        "lean": actual["lean"], "exit_code": actual["exit_code"], "verdict": actual["verdict"],
    }
