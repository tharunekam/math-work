#!/usr/bin/env python3
"""Replay the MO-474969 proposal check and its prospective statement/proof gates.

Inputs are two local Git object stores. The default checks stock lint only.
For the Lean run, pass --private-fc with a disposable, cached formal-conjectures
checkout. Stock check.sh writes to that checkout. The canonical and packet
repositories are read-only. Nothing is published or submitted.
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from datetime import datetime, timezone
from pathlib import Path

BASE = "88894af0bf41552080378ced3bdf2035894c0296"
PACKET = "f8c48f00f8a2bf987d57770f508fb36366f513ee"
FC_COMMIT = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
PREFIX = "research/math-fleet/workers/w03/runs/20261203T2157Z-foreground/"
TARGET = "mo-474969"
PROPOSAL = f"content/proposals/{TARGET}.json"
STATEMENT = f"statements/{TARGET}.lean"
PROOF = f"proofs/{TARGET}.lean"
FILES = {
    PROPOSAL: ("admission/mo-474969.json",
               "924dd6484693ad0347e0d2f1e9a81eee4eae3d88c9254d75b3b599e9814cdac9"),
    STATEMENT: ("proof/" + STATEMENT,
                "1baf643fad4c12a6c016aa0b14e56e11940be43a61c59263a03467b180b827ac"),
    PROOF: ("proof/" + PROOF,
            "ba9fa537ce5e3b22962dbe714b6d5c6bfe72512a4bfdea3a09b3deba9f0465e8"),
}

def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])

def materialize(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)

def read_packet(repo, destination):
    source, digest = FILES[destination]
    data = git(repo, "show", PACKET + ":" + PREFIX + source)
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"wrong packet bytes for {destination}")
    return data

def lint(root, path):
    cmd = [sys.executable, "-I", "tools/lint.py", path, "data/catalog.json"]
    result = subprocess.run(cmd, cwd=root, stdout=subprocess.PIPE)
    result_json = json.loads(result.stdout)
    if (result.returncode == 0) != result_json["ok"]:
        raise RuntimeError(f"inconsistent lint result for {path}")
    return result_json

def identity(data):
    record = b"blob " + str(len(data)).encode() + b"\x00" + data
    return {"bytes": len(data), "git_blob": hashlib.sha1(record).hexdigest(),
            "sha256": hashlib.sha256(data).hexdigest()}

def check_identity(path, value):
    expected = {"file": path, "problem": TARGET, "ok": True, "errors": []}
    if path == STATEMENT:
        expected.update(type="statement", theorem="OMA.S_mo_474969.main",
                        module="OMAStatements.S_mo_474969", imports="Mathlib")
    else:
        expected.update(type="proof", polarity="proof", theorem="OMA.solution",
                        target="type_of% @OMA.S_mo_474969.main",
                        imports="OMAStatements.S_mo_474969", prerequisite=STATEMENT)
    for key, wanted in expected.items():
        if value.get(key) != wanted:
            raise ValueError(f"{path}: {key} expected {wanted!r}, got {value.get(key)!r}")

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("canonical", type=Path, help="open-math-agents Git object store")
    ap.add_argument("packet", type=Path, help="math-work Git object store")
    ap.add_argument("--private-fc", type=Path, help="disposable cached formal-conjectures checkout")
    ap.add_argument("--results", type=Path, help="archive progressive JSON receipts here")
    args = ap.parse_args()
    results = args.results.resolve() if args.results else None
    if results:
        results.mkdir(exist_ok=True, parents=True)
    canonical, packet = args.canonical.resolve(), args.packet.resolve()
    private_fc = args.private_fc.resolve() if args.private_fc else None
    if private_fc:
        if git(private_fc, "rev-parse", "HEAD").decode().strip() != FC_COMMIT:
            raise ValueError(f"expected a private formal-conjectures checkout at {FC_COMMIT}")
        if (private_fc / "OMAStatements/S_mo_474969.lean").exists() or (
                private_fc / ".lake/build/lib/lean/OMAStatements/S_mo_474969.olean").exists():
            raise ValueError("the private formal-conjectures checkout already contains this candidate")
    if git(canonical, "ls-tree", BASE, "--", PROPOSAL, STATEMENT, PROOF):
        raise ValueError("the pinned canonical base unexpectedly contains a candidate path")
    report = {"kind": "local projected pre-admission replay", "catalog_admitted": False,
              "official_oma_verdict": None, "base": BASE, "packet": PACKET,
              "mode": "kernel" if private_fc else "lint", "stages": []}
    def archive(stage, data):
        report["stages"].append({stage: data})
        if results:
            (results / (stage + ".json")).write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
            (results / "receipt.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    report["started_at"] = datetime.now(timezone.utc).isoformat()
    report["formal_conjectures"] = FC_COMMIT
    if private_fc:
        mathlib = git(private_fc / ".lake/packages/mathlib", "rev-parse", "HEAD").decode().strip()
        if mathlib != "0df444a360eaa60ab8c11dca51a86af692955474":
            raise ValueError(f"wrong Mathlib: {mathlib}")
        report["mathlib"] = mathlib
        manifest_bytes = (private_fc / "lake-manifest.json").read_bytes()
        if manifest_bytes != git(private_fc, "show", FC_COMMIT + ":lake-manifest.json"):
            raise ValueError("formal-conjectures manifest differs from the pinned Git object")
        report["formal_manifest_sha256"] = hashlib.sha256(manifest_bytes).hexdigest()
        report["packages"] = {}
        for package in json.loads(manifest_bytes)["packages"]:
            actual = git(private_fc / ".lake/packages" / package["name"], "rev-parse", "HEAD").decode().strip()
            if actual != package["rev"]:
                raise ValueError(f"wrong dependency revision for {package['name']}: {actual}")
            report["packages"][package["name"]] = actual
    with tempfile.TemporaryDirectory(prefix="mo474969-replay-") as temporary:
        root = Path(temporary)
        # Extract only stock tools and inputs these two submissions use. Preserve every
        # canonical proposal file, including the collision check against its title.
        subprocess.run(["git", "-C", str(canonical), "archive", "-o", str(root / "stock.tar"), BASE,
                        "tools/check.sh", "tools/lint.py", "tools/proposal_check.py",
                        "tools/oma_stage.lean", "tools/oma_audit.lean", "tools/large_proofs.txt",
                        "tools/proof_checkout.py", "content/proposals",
                        "data/catalog.json", "data/extra.json",
                        "data/extra2.json", "data/extra3.json.gz", "data/placeholders.json"], check=True)
        subprocess.run(["tar", "-xf", "stock.tar"], cwd=root, check=True)
        (root / "stock.tar").unlink()
        contents = {dest: read_packet(packet, dest) for dest in FILES}
        expected_checks = {"tools/proposal_check.py": "4b7ee3eb3e81689b81e9865899fd61fd0c2947db",
                           "tools/lint.py": "1de1860775096b64aa201a05483e73a5b8309d61",
                           "tools/check.sh": "86418813a1ec40ac6f59c89920c7201c5788af1a",
                           "data/catalog.json": "9c9b1d20803851094031450fef9edfa7c1ff393a"}
        identities = {dest: identity(data) for dest, data in contents.items()}
        for file, oid in expected_checks.items():
            identities[file] = identity((root / file).read_bytes())
            if identities[file]["git_blob"] != oid:
                raise ValueError(f"wrong stock input: {file}")
        archive("exact_inputs", identities)
        # Check the real, unadmitted state before locally projecting the vote.
        materialize(root / STATEMENT, contents[STATEMENT])
        first = lint(root, STATEMENT)
        expected = f"{TARGET} is not a problem waiting for a statement"
        if first["ok"] or expected not in first["errors"]:
            raise ValueError(first)
        (root / STATEMENT).unlink()
        archive("canonical_unadmitted_statement_lint", first)
        materialize(root / PROPOSAL, contents[PROPOSAL])
        subprocess.run([sys.executable, "-I", "tools/proposal_check.py", PROPOSAL],
                       check=True, cwd=root, stdout=sys.stderr)
        # Also execute the exact author-aware stock function used by proposal_vote.py.
        # -I discards PYTHONPATH, so import via a reviewed absolute file and no project search path.
        vote_case = """import importlib.util,json,pathlib,sys
path=pathlib.Path('tools/proposal_check.py').resolve()
spec=importlib.util.spec_from_file_location('stock_proposal', path)
module=importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
p=pathlib.Path(sys.argv[1]); data=json.loads(p.read_bytes())
errors=module.check(data, p.name, 'tharunekam', module.known_catalogue(skip_file=p.name))
print(json.dumps({'author':'tharunekam','errors':errors}))
sys.exit(int(bool(errors)))"""
        author = subprocess.check_output([sys.executable, "-I", "-c", vote_case, PROPOSAL], cwd=root)
        archive("stock_proposal_check", json.loads(author))
        # A local proposal file alone must not make a proof eligible.
        materialize(root / PROOF, contents[PROOF])
        waiting = lint(root, PROOF)
        if waiting["ok"] or waiting.get("missingPrerequisite") != STATEMENT:
            raise ValueError(waiting)
        archive("projected_proposal_only_proof_lint", waiting)
        materialize(root / STATEMENT, contents[STATEMENT])
        env = dict(os.environ)
        for key in ("OMA_CHECK_GIT_SOURCE", "OMA_FC_TEMPLATE", "OMA_FC_SHARED_SOURCES"):
            env.pop(key, None)
        if private_fc:
            env["OMA_FC"] = str(private_fc)
        for path in (STATEMENT, PROOF):
            valid = lint(root, path)
            phase = "statement" if path == STATEMENT else "proof"
            archive("projected_lint_" + phase, valid)
            if not valid["ok"]:
                print(json.dumps(report, indent=2), flush=True)
                return 1
            check_identity(path, valid)
            if private_fc:
                output = root / "verdict.json"
                output.unlink(missing_ok=True)
                cmd = ["bash", "tools/check.sh", path, str(output)]
                done = subprocess.run(cmd, cwd=root, env=env, stdout=sys.stderr)
                verdict = json.loads(output.read_bytes())
                archive("projected_stock_kernel_" + phase, verdict)
                if done.returncode != 0 or verdict.get("verdict") != "accepted":
                    print(json.dumps(report, indent=2), flush=True)
                    return 1
                check_identity(path, verdict)
                reason = ("the statement compiles; it now needs a human review of the translation"
                          if path == STATEMENT else
                          "kernel accepted; axioms within propext, Classical.choice, Quot.sound")
                if verdict["reason"] != reason:
                    raise RuntimeError(f"unexpected stock reason: {verdict['reason']}")
    archive("completed", {"at_utc": datetime.now(timezone.utc).isoformat(),
                          "admission_projected_locally": True, "official_verdict": None})
    print(json.dumps(report, indent=2))
    return 0

if __name__ == "__main__":
    sys.exit(main())
