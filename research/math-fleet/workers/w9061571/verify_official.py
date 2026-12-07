"""Bind a genuine original-checker artifact to the exact registered A262982 proof."""

import argparse
import hashlib
import json
import math
from pathlib import Path
import re
import shlex
import zipfile


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("sha256")
    parser.add_argument("check", help="Exact named entry in official-checks.json")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent
    pins = json.loads((directory / "official-checks.json").read_bytes())
    pin = pins[args.check]
    role = pin["role"]
    # The guarded newer base introduced an infrastructure-error classification.
    canonical_checker = (
        "e3cc4141ebb9e7fa868aff1ba8fd2e33f6c2a26e" if pin["base"] in ("99d3adf6558807f4ff5585c817111bcd95b58764", "95c96a9a3710feb4fe097c569683dbd63032855b")
        else "6098833f653126b3398d5827a352e3c171291b22"
    )
    runner = pin.get("runner", "ubuntu-24.04")
    require(runner in ("ubuntu-24.04", "ubuntu-24.04-arm", "macos-15-intel"), "Unknown execution runner")
    require(role in ("initial", "fork"), "Unknown checker role")
    manifest = json.loads((directory / pin["manifest"]).read_bytes())
    source = (directory / pin["source"]).read_bytes()
    require(digest(args.archive.read_bytes()) == args.sha256, "Artifact digest mismatch")
    require(digest(source) == manifest["source_sha256"], "Submission digest mismatch")
    source_git = hashlib.sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest()
    require(source_git == manifest["source_blob"], "Submission Git object mismatch")

    with zipfile.ZipFile(args.archive) as archive:
        names = archive.namelist()
        require(len(names) == len(set(names)), "Duplicate artifact entries")
        require(all(Path(name).name == name for name in names), "Unexpected artifact layout")
        files = {name: archive.read(name) for name in names}
    recorded_digests = {}
    for line in files["SHA256SUMS"].decode().splitlines():
        checksum, name = line.split("  ./", 1)
        require(name not in recorded_digests, "Duplicate checksum entry")
        recorded_digests[name] = checksum
    require(
        recorded_digests == {name: digest(data) for name, data in files.items() if name != "SHA256SUMS"},
        "Artifact member checksum mismatch",
    )

    inputs = json.loads(files["input.json"])
    require(inputs["worker_commit"] == pin["worker"], "Unexpected worker commit")
    require(inputs["canonical_base"] == pin["base"], "Unexpected upstream base")
    require(inputs["file"] == manifest["path"], "Unexpected submission path")
    require(inputs["parent_git"] == manifest["parent_blob"], "Unexpected registered prerequisite")
    if role == "initial":
        numeric = json.loads(files["numeric-receipt.json"])
        require(numeric["source_git"] == source_git, "Worker source object mismatch")
        require(numeric["source_sha256"] == digest(source), "Worker source digest mismatch")
    else:
        require(json.loads(files["fork-check.json"]) == manifest, "Fork manifest mismatch")
        require(inputs["fork_head"] == manifest["head"], "Unexpected checked fork commit")
        require(
            inputs["checker_blob"] == canonical_checker,
            "Unexpected canonical checker object",
        )

    require(files["lint.exit"].strip() == b"0", "Syntax checker did not exit zero")
    require(files["checker.exit"].strip() == b"0", "Original kernel checker did not exit zero")
    execution = None
    if runner == "macos-15-intel":
        require(role == "fork", "Unexpected native checker role")
        require(manifest["verification_runner"] == runner, "Manifest runner mismatch")
        require(inputs["execution_platform"] == runner, "Recorded runner mismatch")
        require(inputs["formal_commit"] == pin["formal"], "Formal Conjectures pin mismatch")
        require(inputs["mathlib_commit"] == pin["mathlib"], "Mathlib pin mismatch")
        require(inputs["lean_commit"] == pin["lean"], "Native compiler pin mismatch")
        canonical = Path(inputs["canonical_directory"])
        output = Path(inputs["result_directory"])
        require(canonical.is_absolute() and output.is_absolute(), "Nonabsolute checker directories")
        command = [
            "bash", str(canonical / "tools/check.sh"),
            manifest["path"], str(output / "verdict.json"),
        ]
        require(json.loads(files["command.json"]) == command, "Native command array mismatch")
        execution = json.loads(files["execution.json"])
        expected_execution = {
            "platform_system": "Darwin",
            "machine": "x86_64",
            "command": command,
            "cwd": str(canonical),
            "exit_status": 0,
            "outer_timeout_seconds": 6800,
            "outer_timeout_reached": False,
            "original_build_timeout_seconds": 1200,
            "original_lean_timeout_seconds": 1800,
            "enforced_memory_limit_bytes": None,
            "checker_worktree_blob_after": manifest["original_checker_blob"],
            "source_worktree_blob_after": source_git,
            "formal_commit_after": pin["formal"],
            "mathlib_commit_after": pin["mathlib"],
        }
        require(
            all(key in execution and execution[key] == value for key, value in expected_execution.items()),
            "Native execution or after-check source bindings differ",
        )
        require(
            manifest["original_checker_blob"] == canonical_checker,
            "Native checker is not the original canonical script",
        )
        elapsed = execution["wall_seconds"]
        require(
            isinstance(elapsed, (int, float)) and math.isfinite(elapsed) and elapsed >= 0,
            "Invalid native elapsed time",
        )
        require(
            isinstance(execution["rusage_children_maxrss_raw"], int)
            and execution["rusage_children_maxrss_raw"] >= 0,
            "Invalid native resource observation",
        )
    else:
        command = ["bash", "/repo/tools/check.sh", manifest["path"], "/out/verdict.json"]
    require(shlex.split(files["command.txt"].decode()) == command, "Unexpected checker command")
    version = files["lean-version.txt"].decode().strip()
    require(
        "version 4.33.1," in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version,
        "Unexpected compiler pin",
    )
    if runner == "ubuntu-24.04-arm":
        require(role == "fork", "ARM role requires the canonical one-file fork")
        require(inputs.get("execution_platform") == runner and inputs.get("machine") == "aarch64", "ARM architecture binding failed")
        require(inputs.get("hard_memory_limit") == 6442450944, "ARM Linux six-GiB bound differs")
        require("aarch64" in version, "Incorrect native ARM compiler")
    expected = {
        "file": manifest["path"],
        "target": "OMA.R_oeis_a262982_R2.H1",
        "type": "step",
        "theorem": "OMA.solution",
        "errors": [],
        "ok": True,
    }
    lint = json.loads(files["lint.json"])
    verdict = json.loads(files["verdict.json"])
    require(
        all(lint.get(key) == value and verdict.get(key) == value for key, value in expected.items()),
        "Original checker returned a different proposition or an error",
    )
    require(verdict.get("verdict") == "accepted", "Kernel verdict was not accepted")
    require(verdict.get("prerequisite") == manifest["parent_path"], "Prerequisite path mismatch")
    log = verdict["log"]
    require(len(log) < 6000, "Compiler log reached the original truncation limit")
    require(not re.search(r":\d+:\d+: (?:warning|error):", log), "Compiler diagnostics present")
    markers = list(re.finditer(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", log))
    require(len(markers) == 1, "Missing or repeated actual kernel audit marker")
    tail = log[markers[0].end():].strip()
    axioms = []
    if tail != "'OMA.solution' does not depend on any axioms":
        match = re.fullmatch(r"'OMA\.solution' depends on axioms: \[([^\]]*)\]", tail)
        require(match is not None, "Malformed kernel axiom report")
        axioms = match[1].split(", ")
        require(set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}, "Unapproved axiom")

    args.output.mkdir(parents=True, exist_ok=True)
    for name in (
        "verdict.json", "lint.json", "checker.stdout", "checker.stderr", "command.txt",
        "lean-version.txt", "checker.exit", "input.json", "SHA256SUMS",
    ):
        (args.output / name).write_bytes(files[name])
    if execution is not None:
        for name in ("command.json", "execution.json"):
            (args.output / name).write_bytes(files[name])
    receipt = {
        **expected,
        "execution_runner": runner,
        "execution": execution,
        "worker_commit": pin["worker"],
        "base": pin["base"],
        "fork": manifest["head"] if role == "fork" else None,
        "run": pin["run"],
        "job": pin["job"],
        "source_git": source_git,
        "source_sha256": digest(source),
        "axioms": axioms,
        "version": version,
        "artifact_sha256": args.sha256,
        "verdict_sha256": digest(files["verdict.json"]),
    }
    (args.output / "replay-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt))


if __name__ == "__main__":
    main()
