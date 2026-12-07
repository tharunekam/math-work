"""Bind a genuine original-checker artifact to the exact registered A262982 proof."""

import argparse
import hashlib
import json
from pathlib import Path
import re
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
    parser.add_argument("role", choices=["initial", "fork"])
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent
    manifest = json.loads((directory / "certificate/fork-check.json").read_bytes())
    source = (directory / "certificate" / manifest["path"]).read_bytes()
    roles = {
        "initial": {
            "worker": "f4cb88d43d0261088c60980e4e860282d2104649",
            "base": "30300bd2b2327458abd89fad15dd6a64901bae42",
            "run": 47738685738,
            "job": 146364623815,
        },
        "fork": {
            "worker": "20133b5ff2eee3c21f71a8f2b48334f32272acad",
            "base": manifest["base"],
            "run": 47739026057,
            "job": 146365689709,
        },
    }
    pin = roles[args.role]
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
    if args.role == "initial":
        numeric = json.loads(files["numeric-receipt.json"])
        require(numeric["source_git"] == source_git, "Worker source object mismatch")
        require(numeric["source_sha256"] == digest(source), "Worker source digest mismatch")
    else:
        require(json.loads(files["fork-check.json"]) == manifest, "Fork manifest mismatch")
        require(inputs["fork_head"] == manifest["head"], "Unexpected checked fork commit")
        require(
            inputs["checker_blob"] == "6098833f653126b3398d5827a352e3c171291b22",
            "Unexpected canonical checker object",
        )

    require(files["lint.exit"].strip() == b"0", "Syntax checker did not exit zero")
    require(files["checker.exit"].strip() == b"0", "Original kernel checker did not exit zero")
    require(
        files["command.txt"].decode().split()
        == ["bash", "/repo/tools/check.sh", manifest["path"], "/out/verdict.json"],
        "Unexpected checker command",
    )
    version = files["lean-version.txt"].decode().strip()
    require(
        "version 4.33.1," in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version,
        "Unexpected compiler pin",
    )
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
    receipt = {
        **expected,
        "worker_commit": pin["worker"],
        "base": pin["base"],
        "fork": manifest["head"] if args.role == "fork" else None,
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
