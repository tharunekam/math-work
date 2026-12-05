"""Verify the provenance and exact-target verdict of a W141 official checker archive."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from zipfile import ZipFile


def validate(archive, source, worker_commit, *, clean_base=None, clean_fork=None):
    target = "Erdos64.erdos_64.R4.H1.R1.H1.R1.H1"
    path = f"proofs/{target}.lean"
    module = "OMAReductions.R_Erdos64_erdos_64_R4_H1_R1_H1_R1"
    canonical = "91fb9c2dc8174c34f345dc48e8310df4a6f527dc"
    formal = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
    mathlib = "0df444a360eaa60ab8c11dca51a86af692955474"
    lean = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
    if (clean_base is None) != (clean_fork is None):
        raise ValueError("a clean submission receipt needs both its canonical base and fork head")
    if clean_base is not None:
        if not all(re.fullmatch(r"[a-f0-9]{40}", ref) for ref in (clean_base, clean_fork)):
            raise ValueError("expected immutable clean-submission Git commits")
        canonical = clean_base
    if not re.fullmatch(r"[a-f0-9]{40}", worker_commit):
        raise ValueError("expected the immutable workflow head")
    digest = sha256(source.read_bytes()).hexdigest()
    with ZipFile(archive) as artifact:
        if len(artifact.namelist()) != len(set(artifact.namelist())):
            raise ValueError("duplicate artifact member")
        def text(name):
            return artifact.read(name).decode()
        if clean_fork is not None:
            if text("fork-head.txt").splitlines() != [clean_fork]:
                raise ValueError("clean branch head differs")
            if text("fork-diff.txt") != f"A\t{path}\n":
                raise ValueError("clean branch diff differs from the single target addition")
        elif {"fork-head.txt", "fork-diff.txt"}.intersection(artifact.namelist()):
            raise ValueError("supply both clean branch commits to verify this artifact")
        if text("revisions.txt").splitlines() != [canonical, formal, mathlib, worker_commit]:
            raise ValueError("checker inputs differ")
        if text("proof.sha256").strip().split() != [digest, f"canonical/{path}"]:
            raise ValueError("proof digest or location differs")
        command = f"bash /repo/tools/check.sh {path} /out/verdict.json"
        if text("command.txt").strip() != command:
            raise ValueError("a different command was run")
        version = text("lean-version.txt").strip()
        if not version.startswith("Lean (version 4.33.1,") or f"commit {lean}," not in version:
            raise ValueError("unexpected kernel")
        lint, verdict = json.loads(text("lint.txt")), json.loads(text("verdict.json"))
        expected = {"file": path, "problem": target, "type": "step", "polarity": "proof",
                    "theorem": "OMA.solution", "target": "OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1.H1",
                    "imports": module, "prerequisite": "reductions/Erdos64.erdos_64.R4.H1.R1.H1.R1.lean",
                    "ok": True, "errors": []}
        if any(record.get(k) != v for record in (lint, verdict) for k, v in expected.items()):
            raise ValueError("the official checker did not check the exact canonical proposition")
        status = int(text("checker.exit").strip())
        output = text("checker.log")
        if status != 0 or verdict.get("verdict") != "accepted":
            raise ValueError(f"official checker exited {status}: {verdict.get('reason')}: {verdict.get('log')}")
        whitelist = "kernel accepted; axioms within propext, Classical.choice, Quot.sound"
        if verdict.get("reason") != whitelist:
            raise ValueError("missing canonical axiom audit")
    result = {"proof": path, "proof_sha256": digest, "worker_commit": worker_commit,
            "canonical_commit": canonical, "formal_conjectures_commit": formal, "mathlib_commit": mathlib,
            "lean_version": version, "command": command, "checker_exit": status, "checker_stdout": output,
            "verdict": verdict, "artifact_sha256": sha256(archive.read_bytes()).hexdigest()}
    if clean_fork is not None:
        result["clean_fork_commit"] = clean_fork
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("source", type=Path)
    parser.add_argument("worker_commit")
    parser.add_argument("--clean-base", help="exact upstream parent used by the clean-fork job")
    parser.add_argument("--clean-fork", help="exact one-file submission commit checked by that job")
    args = parser.parse_args()
    print(json.dumps(validate(args.archive, args.source, args.worker_commit,
                              clean_base=args.clean_base, clean_fork=args.clean_fork), indent=2))
