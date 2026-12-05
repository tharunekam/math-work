"""Validate the original and clean official checker ZIPs for one registered proof."""
import argparse
import hashlib
import json
from pathlib import Path
from zipfile import ZipFile

FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"


def check_zip(archive, expected_digest, manifest, source_digest, evidence_commit, clean):
    if hashlib.sha256(archive.read_bytes()).hexdigest() != expected_digest:
        raise ValueError(f"{archive}: ZIP differs from GitHub's artifact digest")
    path = manifest["path"]
    problem = Path(path).stem
    with ZipFile(archive) as source:
        def field(name):
            return source.read(name).decode().strip()

        verdict = json.loads(field("verdict.json"))
        lint = json.loads(field("lint.json"))
        common = {"file": path, "problem": problem, "kind": "open", "polarity": "proof",
                  "theorem": "OMA.solution", "ok": True, "errors": []}
        for check in (lint, verdict):
            if any(check.get(k) != v for k, v in common.items()):
                raise ValueError(f"{archive}: wrong registered target or checker errors")
        expected = {"exit": "0", "evidence-commit": evidence_commit, "formal-commit": FORMAL}
        if clean:
            expected.update({"canonical-commit": manifest["base"],
                             "clean-submission-commit": manifest["head"],
                             "clean-submission-tree": manifest["tree"]})
        if any(field(k) != v for k, v in expected.items()):
            raise ValueError(f"{archive}: source revision, clean tree, or exit differs")
        if field("input.sha256").split() != [source_digest, "canonical/" + path]:
            raise ValueError(f"{archive}: the checker used different Lean bytes")
        if LEAN not in field("lean-version") or verdict.get("verdict") != "accepted":
            raise ValueError(f"{archive}: toolchain or kernel acceptance differs")
        return {"registered_target": verdict["target"], "prerequisite": verdict["prerequisite"],
                "zip_sha256": expected_digest, "verdict_sha256": hashlib.sha256(
                    source.read("verdict.json")).hexdigest(), "canonical_base": field("canonical-commit"),
                "evidence_commit": evidence_commit, "reason": verdict["reason"], "exit": 0}


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("area", type=Path, help="worker case directory containing candidate/ and submission/clean.json")
    for prefix in ("first", "clean"):
        cli.add_argument("--" + prefix + "-zip", required=True, type=Path)
        cli.add_argument("--" + prefix + "-zip-sha256", required=True, help="GitHub Actions artifact digest")
        cli.add_argument("--" + prefix + "-evidence-commit", required=True)
    args = cli.parse_args()
    manifest = json.loads((args.area / "submission" / "clean.json").read_text())
    path = manifest["path"]
    if manifest["changed_paths"] != ["A\t" + path] or path != "proofs/" + Path(path).name:
        raise ValueError("Expected one added registered proof on the clean branch")
    proof = (args.area / "candidate" / Path(path).name).read_bytes()
    digest = hashlib.sha256(proof).hexdigest()
    git_blob = hashlib.sha1(f"blob {len(proof)}\0".encode() + proof).hexdigest()
    if digest != manifest["sha256"] or git_blob != manifest["blob"]:
        raise ValueError("Current source differs from the clean proof")
    first = check_zip(args.first_zip, args.first_zip_sha256, manifest, digest,
                      args.first_evidence_commit, False)
    second = check_zip(args.clean_zip, args.clean_zip_sha256, manifest, digest,
                       args.clean_evidence_commit, True)
    if first["zip_sha256"] == second["zip_sha256"] or any(
        first[k] != second[k] for k in ("registered_target", "prerequisite")
    ):
        raise ValueError("Expected two separate checks of the same registered theorem")
    if manifest.get("prerequisite", second["prerequisite"]) != second["prerequisite"]:
        raise ValueError("Manifest names a different prerequisite")
    print(json.dumps({"status": "CLEAN_KERNEL_ACCEPTED", "path": path, "source_sha256": digest,
                      "proof_blob": git_blob, "clean_commit": manifest["head"], "tree": manifest["tree"],
                      "formal_conjectures": FORMAL, "lean_commit": LEAN, "first": first, "clean": second}, indent=2))


if __name__ == "__main__":
    main()
