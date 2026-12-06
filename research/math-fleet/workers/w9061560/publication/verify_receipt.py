"""Independently bind one original W245 checker archive to its Lean source and Git revisions."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import zipfile

LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def audit_verdict(verdict, expected):
    for key, value in expected.items():
        require(verdict.get(key) == value, f"wrong {key} in stock output")
    require(verdict.get("ok") is True and verdict.get("errors") == [], "stock diagnostics")
    require(verdict.get("verdict") == "accepted", "kernel verdict")
    log = verdict["log"]
    require(len(log) < 6000, "truncated compiler log")
    require(not re.search(r":\d+:\d+: (?:warning|error):", log), "compiler diagnostic")
    markers = list(re.finditer(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", log))
    require(len(markers) == 1, "missing unique kernel audit marker")
    report = log[markers[0].end():].strip()
    theorem = re.escape("'" + expected["theorem"] + "'")
    if re.fullmatch(theorem + r" does not depend on any axioms", report):
        return []
    match = re.fullmatch(theorem + r" depends on axioms: \[([^\]]*)\]", report)
    require(match, "unexpected kernel axiom report")
    axioms = [name.strip() for name in match.group(1).split(",")]
    require(set(axioms) <= STANDARD_AXIOMS, "unapproved axioms in original report")
    return axioms


def verify(raw, expected_digest, source, file, worker, base, fork):
    require(sha256(raw) == expected_digest, "GitHub artifact digest mismatch")
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        names = archive.namelist()
        require(len(set(names)) == len(names), "duplicate ZIP members")
        require(all(Path(n).name == n and n not in {".", ".."} for n in names), "unexpected archive layout")
        data = {name: archive.read(name) for name in names}
    manifest = {}
    for line in data["SHA256SUMS"].decode().splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  \./([^/]+)", line)
        require(match is not None, "malformed receipt checksum")
        digest, name = match.groups()
        require(name not in manifest, "duplicate receipt checksum")
        manifest[name] = digest
    require(manifest == {n: sha256(b) for n, b in data.items() if n != "SHA256SUMS"}, "receipt checksum mismatch")
    git_blob = hashlib.sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest()
    digest = sha256(source)
    require(data["lint.exit"].strip() == b"0" and data["checker.exit"].strip() == b"0", "checker exit")
    require(data["command.txt"].decode().split() == ["bash", "/repo/tools/check.sh", file, "/out/verdict.json"], "different checker command")
    version = data["lean-version.txt"].decode().strip()
    require("version 4.33.1," in version and "commit " + LEAN in version, "Lean version mismatch")
    pieces = Path(file).stem.split(".")
    require(len(pieces) >= 3 and Path(file).suffix == ".lean", "invalid Lean path")
    reduction = Path(file).parent.as_posix() == "reductions"
    if reduction:
        require(re.fullmatch(r"R\d+", pieces[-1]), "invalid reduction identifier")
        target_parts = pieces[:-1]
        theorem = "OMA.R_" + "_".join(pieces) + ".main"
    else:
        require(Path(file).parent.as_posix() == "proofs", "invalid proof directory")
        target_parts = pieces
        theorem = "OMA.solution"
    require(re.fullmatch(r"H\d+", target_parts[-1]), "invalid step identifier")
    target = "OMA.R_" + "_".join(target_parts[:-1]) + "." + target_parts[-1]
    expected = {"file": file, "type": "reduction" if reduction else "step", "theorem": theorem, "target": target}
    lint = json.loads(data["lint.json"])
    require(lint.get("ok") is True and lint.get("errors") == [] and all(lint.get(k) == v for k, v in expected.items()), "stock syntax check")
    if "input.json" in data:
        bound = json.loads(data["input.json"])
        match = {"file": file, "worker_commit": worker, "canonical_base": base, "fork_head": fork,
                 "git_blob": git_blob, "bytes": len(source), "sha256": digest, "target": target, "theorem": theorem}
        require(all(bound.get(k) == v for k, v in match.items()), "partition input binding")
    else:
        revisions = dict(line.split("=", 1) for line in data["revisions.txt"].decode().splitlines())
        require(revisions == {"canonical": base, "formal": FORMAL, "mathlib": MATHLIB, "worker_commit": worker,
                              "clean_fork": fork or "", "proof_blob": git_blob}, "direct input binding")
        require(data["proof.sha256"].decode().split() == [digest, "canonical/" + file], "direct source digest")
    axioms = audit_verdict(json.loads(data["verdict.json"]), expected)
    return {**expected, "worker_commit": worker, "base": base, "fork_head": fork, "git_blob": git_blob,
            "source_sha256": digest, "source_bytes": len(source), "artifact_sha256": expected_digest,
            "lean": version, "axioms": axioms, "checker_exit": 0}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--digest", required=True)
    parser.add_argument("--source", required=True, type=Path)
    parser.add_argument("--file", required=True)
    parser.add_argument("--worker", required=True)
    parser.add_argument("--base", required=True)
    parser.add_argument("--fork")
    args = parser.parse_args()
    result = verify(args.archive.read_bytes(), args.digest, args.source.read_bytes(), args.file,
                    args.worker, args.base, args.fork)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
