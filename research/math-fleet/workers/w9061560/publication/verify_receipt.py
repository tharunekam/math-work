"""Independently bind one original Green 14 checker archive to its Lean source and Git revisions."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import shlex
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
    match = re.fullmatch(theorem + r" depends on axioms:\s*\[([^\]]*)\]", report)
    require(match, "unexpected kernel axiom report")
    axioms = [name.strip() for name in match.group(1).split(",")]
    require(set(axioms) <= STANDARD_AXIOMS, "unapproved axioms in original report")
    return axioms


MAC_RUN = 47772349878
MAC_WORKER = "d964ee19f39cf4f0da8e3fe67bdb394bf3b96400"
MAC_BASE = "7e6b05fc53cddc6821ff9ee689262533ae72e518"
MAC_FORK = "6a859606b064819efe9b5243739e120a7cd291bd"
MAC_CHECKER = "6098833f653126b3398d5827a352e3c171291b22"
MAC_SOURCE = "f38f52e2d00fa28e8c22e147411c0f9253682de4"
MAC_TARGET = "reductions/Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1.lean"
MAC_ROLES = {
    "worker": ("356e76327e560b2d286dc61fbe8e9fafa670cce7",
               "7529f8db9bb42684c429321310d3853fc1e5a4b4", 146471507180),
    "clean-fork": ("d37db4bfef7ac02e115ea910ae39ae81a4caa75f",
                   "8f9f02bd575d5ce00572ea04a060df3ff9104710", 146471506737),
}


MAC_EXECUTIONS = {
    146471506737: ("clean-fork", MAC_RUN, MAC_WORKER, 1),
    146471507180: ("worker", MAC_RUN, MAC_WORKER, 1),
    146566021865: ("worker", MAC_RUN, MAC_WORKER, 2),
    146568855440: ("worker", 47801620736, "ef7339dbebdf8060c7fe0c06126a9083fc27113f", 1),
}

def mac_execution(custody, job=None):
    if job is None:
        job = MAC_ROLES[custody][2]
    require(job in MAC_EXECUTIONS and MAC_EXECUTIONS[job][0] == custody, "Unbound stock job")
    _, run, workflow, attempt = MAC_EXECUTIONS[job]
    return job, run, workflow, attempt


def audit_parent_platform(data, file, worker, base, fork, git_blob, platform_role, job_id=None):
    if platform_role is None:
        require(data["command.txt"].decode().split() ==
                ["bash", "/repo/tools/check.sh", file, "/out/verdict.json"],
                "different checker command")
        return {}

    require(platform_role in MAC_ROLES, "unknown macOS parent custody")
    source_worker, source_manifest, _ = MAC_ROLES[platform_role]
    job, run, workflow, attempt = mac_execution(platform_role, job_id)
    require(file == MAC_TARGET and worker == workflow and base == MAC_BASE
            and git_blob == MAC_SOURCE, "unexpected native parent input")
    require(fork == (MAC_FORK if platform_role == "clean-fork" else None),
            "unexpected native parent fork")
    bound = json.loads(data["input.json"])
    execution = json.loads(data["execution.json"])
    args = json.loads(data["command.json"])
    directory = Path(bound["canonical_directory"])
    result = Path(bound["result_directory"])
    require(directory.is_absolute() and directory.name == "canonical"
            and result.name == "result" and directory.parent == result.parent,
            "invalid hosted original checker directories")
    expected = ["bash", str(directory / "tools/check.sh"), file, str(result / "verdict.json")]
    require(args == expected and execution["command"] == expected and
            shlex.split(data["command.txt"].decode()) == expected, "native official command")
    require(bound.get("execution_platform") == "macos-15-intel" and
            bound.get("source_custody") == platform_role and
            bound.get("source_worker_commit") == source_worker and
            bound.get("source_manifest_blob") == source_manifest and
            bound.get("formal_commit") == FORMAL and bound.get("mathlib_commit") == MATHLIB
            and bound.get("lean_commit") == LEAN, "native role source pins")
    metadata = {
        "platform_system": "Darwin", "machine": "x86_64", "cwd": str(directory),
        "exit_status": 0, "outer_timeout_seconds": 6800, "outer_timeout_reached": False,
        "original_build_timeout_seconds": 1200, "original_lean_timeout_seconds": 1800,
        "maxrss_units": "bytes on Darwin", "enforced_memory_limit_bytes": None,
        "checker_worktree_blob_after": MAC_CHECKER, "source_worktree_blob_after": MAC_SOURCE,
        "formal_commit_after": FORMAL, "mathlib_commit_after": MATHLIB,
    }
    require(set(metadata) <= set(execution) and all(execution[k] == v for k, v in metadata.items()),
            "native original checker execution record")
    require(type(execution.get("rusage_children_maxrss_raw")) is int and
            execution["rusage_children_maxrss_raw"] > 0 and execution["wall_seconds"] > 0,
            "native recorded resources")
    return {"execution_platform": "macos-15-intel", "platform_role": platform_role,
            "source_worker_commit": source_worker, "source_manifest_blob": source_manifest,
            "workflow_run": run, "workflow_attempt": attempt, "job": job,
            "enforced_memory_limit_bytes": None,
            "observed_rusage_children_maxrss_bytes": execution["rusage_children_maxrss_raw"],
            "command": expected}

def verify(raw, expected_digest, source, file, worker, base, fork, platform_role=None, job_id=None):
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
    platform = audit_parent_platform(data, file, worker, base, fork, git_blob, platform_role, job_id)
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
    return {**expected, **platform, "worker_commit": worker, "base": base, "fork_head": fork, "git_blob": git_blob,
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
    parser.add_argument("--macos-parent-role", choices=sorted(MAC_ROLES))
    parser.add_argument("--macos-parent-job", type=int)
    args = parser.parse_args()
    result = verify(args.archive.read_bytes(), args.digest, args.source.read_bytes(), args.file,
                    args.worker, args.base, args.fork, args.macos_parent_role, args.macos_parent_job)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
