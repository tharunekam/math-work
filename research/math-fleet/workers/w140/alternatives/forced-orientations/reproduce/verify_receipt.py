"""Authenticate one of the four W140 Actions archives against the emitted Lean sources."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from zipfile import ZipFile


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def checksums(text):
    result = {}
    for line in text.splitlines():
        digest, name = line.split("  ", 1)
        name = name.removeprefix("./")
        require(re.fullmatch(r"[a-f0-9]{64}", digest), "Invalid SHA-256")
        require(name not in result, f"Duplicate checksum for {name}")
        result[name] = digest
    return result


def assignments(text):
    return dict(line.split("=", 1) for line in text.splitlines())


def verify(args):
    require(sha256(args.archive.read_bytes()).hexdigest() == args.digest, "Original ZIP digest differs")
    with ZipFile(args.archive) as archive:
        names = archive.namelist()
        require(len(names) == len(set(names)), "Duplicate archive entries")
        require(all(Path(n).name == n and n not in (".", "..") for n in names), "Archive contains nested names")
        entries = {name: archive.read(name) for name in names}
    recorded = checksums(entries["SHA256SUMS"].decode())
    require(set(recorded) == set(entries) - {"SHA256SUMS"}, "Incomplete member manifest")
    for name, checksum in recorded.items():
        require(sha256(entries[name]).hexdigest() == checksum, f"Corrupt member {name}")
    def read(name):
        return entries[name].decode()
    revisions = assignments(read("revisions.txt"))
    require(revisions == {
        "canonical": args.canonical, "formal": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
        "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474", "worker_commit": args.worker,
    }, "Unexpected worker, canonical or dependency revision")
    require(assignments(read("transport.txt")) == {"fork_commit": args.fork}, "Wrong clean fork revision")
    packet = args.packet
    paths = sorted(path.relative_to(packet).as_posix()
                   for kind in ("reductions", "proofs") for path in (packet / kind).glob("*.lean"))
    require(len(paths) == 4, "Expected three proofs and their reduction")
    expected_sources = {"canonical/" + name: sha256((packet / name).read_bytes()).hexdigest() for name in paths}
    require(checksums(read("sources.sha256")) == expected_sources, "Different Lean packet")
    if args.fork:
        expected_diff = ["A\t" + name for name in paths]
        require(read("fork-diff.txt").splitlines() == expected_diff, "Unexpected clean fork diff")
        require(read("expected-fork-diff.txt").splitlines() == expected_diff, "Wrong path manifest")
    lint = json.loads(read("lint.json"))
    file = lint["file"]
    require(file in paths and lint["ok"] is True and lint["errors"] == [], "Different target or linter rejection")
    expected_lint = json.loads((packet / (Path(file).stem + ".lint.json")).read_bytes())
    for key in ("file", "type", "problem", "target", "theorem", "imports", "errors", "ok"):
        require(lint.get(key) == expected_lint.get(key), f"Unexpected lint {key}")
    require("819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in read("lean-version.txt"), "Wrong Lean version")
    require(read("command.txt").split() == ["bash", "/repo/tools/check.sh", file, "/out/verdict.json"], "Unexpected checker invocation")
    verdict = json.loads(read("verdict.json"))
    require(all(verdict.get(k) == v for k, v in lint.items()), "Checker disagrees with its linter")
    accepted = verdict["verdict"] == "accepted"
    checker_exit = int(read("checker.exit"))
    require(accepted == (checker_exit == 0), "Checker process exit and verdict disagree")
    warnings = re.findall(r"(?m)^.*:\d+:\d+: (?:warning|error):[^\n]*", verdict["log"])
    if accepted:
        require(len(verdict["log"]) < 6000 and not warnings, "Accepted source has warnings or truncated logs")
        require("axioms within propext, Classical.choice, Quot.sound" in verdict["reason"], "Missing official axiom validation")
    return {
        "run_id": args.run, "job_id": args.job, "artifact_id": args.artifact,
        "artifact_sha256": args.digest, "verified_members": len(recorded),
        "source_sha256": expected_sources["canonical/" + file],
        "canonical": args.canonical, "worker_commit": args.worker, "clean_fork_commit": args.fork or None,
        "file": file, "target": verdict["target"], "theorem": verdict["theorem"],
        "command": read("command.txt").strip(), "lean": read("lean-version.txt").strip(),
        "checker_exit": checker_exit, "verdict": verdict["verdict"], "reason": verdict["reason"],
        "diagnostics": verdict["log"], "warnings_or_errors": warnings,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("digest")
    for name in ("run", "job", "artifact"):
        parser.add_argument("--" + name, type=int, required=True)
    parser.add_argument("--worker", required=True)
    parser.add_argument("--canonical", required=True)
    parser.add_argument("--fork", default="")
    parser.add_argument("--packet", type=Path, required=True)
    print(json.dumps(verify(parser.parse_args()), indent=2))
