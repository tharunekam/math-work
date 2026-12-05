"""Audit a W154 batch ZIP offline against a trusted request, source tree and Git pins.

Pass the Actions-provided artifact SHA-256 to authenticate the exact downloaded ZIP bytes.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import zipfile

FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
LAKE_MANIFEST = "c8ffc0d59f492007162fe54c68396e4b9f2f305fcf69210a7fbaf0b18fcd8cd9"
LEAN = "Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)"
PACKAGES = {
    "mathlib": "0df444a360eaa60ab8c11dca51a86af692955474",
    "plausible": "b7eb3304aeae834b12dda98993a37f6a41f6f0bb",
    "LeanSearchClient": "5f4d51b81cbd3f6b32b156bfad9056621a040404",
    "importGraph": "16f02aa7642864af59f1ff0e384a015994db9118",
    "proofwidgets": "4be2e3d5087eeb272cf5a8853b8f9dd025ef5957",
    "aesop": "3448c0bcc5ce01b2d1546e483ec3620e32df3d0e",
    "Qq": "92c15be17b7caf78c2ad767ec40f89052d908d81",
    "batteries": "4488d40d070b9700d4d5a6aa342f0d40c31b2a2d",
    "Cli": "6130a47896ce867c6a4a55373441e59e565bad0f",
}
TOOLS = {"tools/proof_checkout.py": "a13369755aaf056681e56e446673c55d7fbd145d",
         "tools/lint.py": "1de1860775096b64aa201a05483e73a5b8309d61",
         "tools/check.sh": "86418813a1ec40ac6f59c89920c7201c5788af1a",
         "tools/oma_stage.lean": "e0e6064c6c70e6e184a9186571a4a4131bfc128b"}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SHA = re.compile("[a-f0-9]{40}")


def check(test, error):
    if not test:
        raise ValueError(error)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def parse(data):
    def unique(items):
        out = dict(items)
        check(len(out) == len(items), "Duplicate JSON key")
        return out
    return json.loads(data, object_pairs_hook=unique)


def compare(actual, expected, context):
    for name, value in expected.items():
        check(name in actual and type(actual[name]) is type(value) and actual[name] == value,
              f"{context}: incorrect {name}")


def audit_axioms(log):
    markers = list(re.finditer(r"(?m)^OMA_AUDIT_[a-f0-9]{32}$", log))
    check(markers, "Missing official axiom marker")
    tail = log[markers[-1].end():].strip()
    reports = re.findall(r"(?m)^'[^'\n]+' (?:depends on axioms: \[[^\]]*\]|does not depend on any axioms)[ \t]*$", tail)
    check(len(reports) == 1, "Missing or ambiguous axiom report after the marker")
    if reports[0].strip() == "'OMA.solution' does not depend on any axioms":
        return []
    m = re.fullmatch(r"'OMA\.solution' depends on axioms: \[([^\]]*)\][ \t]*", reports[0])
    check(m, "Wrong axiom report declaration")
    values = [x.strip() for x in m[1].split(",") if x.strip()]
    check(set(values) <= ALLOWED, "Forbidden axiom")
    return values


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args],
                                   env={**os.environ, "GIT_NO_LAZY_FETCH":"1", "GIT_ALLOW_PROTOCOL":""})


def check_one(z, entry, prepared, summary_row, source, pins):
    identifier = entry["id"]
    leaf = re.fullmatch(r"([A-Za-z0-9][A-Za-z0-9_.'-]*\.R[0-9]{1,2})\.(H[1-4])", identifier)
    check(leaf, "Malformed registered step ID")
    parent, step = leaf.groups()
    module = "R_" + re.sub(r"[^A-Za-z0-9]", "_", parent)
    statement = f"OMA.{module}.{step}"
    file = f"proofs/{identifier}.lean"
    sub = f"proofs/{identifier}/"
    check(z.read(sub + "submitted.lean") == source and sha(source) == entry["sha256"], "Source bytes or digest differ")
    blob = hashlib.sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest()
    proof = {**entry, "file":file, "bytes":len(source), "source_blob":blob, "expected_target":statement}
    compare(prepared, proof, "preparation")
    row = parse(z.read(sub + "receipt.json"))
    check(row == summary_row, "Summary and individual receipt differ")
    compare(row, {**proof, **pins, "accepted":True, "raw_verdict":sub+"verdict.json",
                  "proof_checkout_exit":0, "lint_exit":0, "checker_exit":0}, "proof receipt")
    commands = {"proof_checkout":["python3","-I","tools/proof_checkout.py",file],
                "lint":["python3","-I","tools/lint.py",file,"data/catalog.json"], "checker":["bash","tools/check.sh",file]}
    for name, expected in commands.items():
        command = parse(z.read(sub + name + "-command.json"))
        compare(command, {"exit_code":0}, name)
        argv = command["argv"]
        if name == "checker":
            check(isinstance(argv, list) and len(argv) == 4, "Invalid checker invocation")
            dest = PurePosixPath(argv[-1])
            check(dest.is_absolute() and ".." not in dest.parts and
                  dest.parts[-4:] == ("results","proofs",identifier,"verdict.json"), "Wrong checker result path")
            argv = argv[:-1]
        check(argv == expected, f"Unexpected {name} command")
        z.getinfo(sub + name + ".stdout")
        z.getinfo(sub + name + ".stderr")
    lint = parse(z.read(sub + "lint.stdout"))
    raw = z.read(sub + "verdict.json")
    verdict = parse(raw)
    compare(lint, {"file":file, "problem":identifier, "type":"step", "ok":True, "polarity":"proof", "errors":[],
                   "theorem":"OMA.solution", "target":statement, "prerequisite":f"reductions/{parent}.lean",
                   "needsReduction":parent, "imports":f"OMAReductions.{module}"}, "official lint")
    compare(verdict, lint, "official verdict versus lint")
    compare(verdict, {"verdict":"accepted", "reason":"kernel accepted; axioms within propext, Classical.choice, Quot.sound"},
            "official verdict")
    axioms = audit_axioms(verdict["log"])
    compare(row, {"raw_verdict_sha256":sha(raw), "official_verdict":"accepted", "reason":verdict["reason"],
                  "axioms":axioms}, "official report")
    return {"file":file, "sha256":sha(source), "verdict_sha256":sha(raw), "target":statement, "axioms":axioms}


def audit(args):
    request_bytes = args.manifest.read_bytes()
    req = parse(request_bytes)
    check(SHA.fullmatch(args.evidence_sha) and SHA.fullmatch(args.base), "Invalid expected Git SHA")
    check(req["upstream_base"] == args.base, "Trusted request has a different base")
    sub_commit = req.get("submission_commit")
    if sub_commit is not None:
        check(SHA.fullmatch(sub_commit), "Invalid clean fork SHA")
    if args.proof_commit:
        check(SHA.fullmatch(args.proof_commit) and (not sub_commit or args.proof_commit == sub_commit),
              "Invalid or conflicting expected proof SHA")
    if args.artifact_sha256:
        with args.zip.open("rb") as stream:
            check(hashlib.file_digest(stream, "sha256").hexdigest() == args.artifact_sha256.removeprefix("sha256:"),
                  "GitHub artifact digest differs")
    if args.evidence_git:
        committed = git(args.evidence_git, "show", args.evidence_sha + ":research/math-fleet/workers/w154/batch/current.json")
        check(committed == request_bytes, "Trusted request differs from the pinned evidence Git commit")
    entries = req["entries"]
    ids = {e["id"] for e in entries}
    check(entries and len(ids) == len(entries) == len({e["source_path"] for e in entries}), "Duplicate or empty request")
    tools = TOOLS
    if args.canonical_git:
        tools = {path:git(args.canonical_git, "rev-parse", args.base + ":" + path).decode().strip() for path in TOOLS}
    with zipfile.ZipFile(args.zip) as z:
        names = z.namelist()
        check(len(names) == len(set(names)), "ZIP has duplicate member names")
        check(z.read("request.json") == request_bytes, "ZIP does not contain the exact trusted request")
        prep = parse(z.read("preparation.json"))
        summ = parse(z.read("summary.json"))
        compare(parse(z.read("environment.json")), {"formal_commit":FORMAL, "manifest_sha256":LAKE_MANIFEST,
                "packages":PACKAGES, "lean_version":LEAN}, "environment")
        check(z.read("lean-version.txt").decode().strip() == LEAN, "Wrong raw Lean version")
        head = args.proof_commit or sub_commit or prep["proof_commit"]
        check(SHA.fullmatch(head) and SHA.fullmatch(prep["proof_tree"]), "Invalid proof commit/tree")
        run = args.run_id or prep["run_id"]
        attempt = args.run_attempt or prep["run_attempt"]
        check(str(run).isdigit() and str(attempt).isdigit(), "Invalid run ID or attempt")
        pins = {"evidence_commit":args.evidence_sha, "upstream_base":args.base, "proof_commit":head,
                "run_id":str(run), "run_attempt":str(attempt)}
        compare(prep, {**pins, "submission_commit":sub_commit, "formal_commit":FORMAL, "canonical_tools":tools},
                "preparation")
        compare(summ, {**pins, "submission_commit":sub_commit, "expected":len(ids), "completed":len(ids)}, "summary")
        check(sorted(prep["canonical_diff"]) == sorted("A\tproofs/" + i + ".lean" for i in ids), "Unexpected canonical diff")
        if args.proof_git:
            exact_parent = git(args.proof_git, "show", "-s", "--format=%P", head).decode().strip()
            exact_tree = git(args.proof_git, "rev-parse", head+"^{tree}").decode().strip()
            exact_diff = git(args.proof_git, "diff", "--no-renames", "--name-status", args.base, head).decode().splitlines()
            check(exact_parent == args.base and exact_tree == prep["proof_tree"] and
                  sorted(exact_diff) == sorted(prep["canonical_diff"]), "Actual proof Git tree or ancestry differs")
        actual_ids = {p.split("/")[1] for p in names if p.startswith("proofs/") and len(p.rstrip("/").split("/")) > 1}
        check(ids == set(prep["proofs"]) == set(summ["proofs"]) == actual_ids, "Proof set differs")
        verified, failed = {}, {}
        for entry in entries:
            identifier, name = entry["id"], entry["source_path"]
            try:
                check(not PurePosixPath(name).is_absolute() and
                      all(x not in {"", ".", ".."} for x in name.split("/")), "Invalid source path")
                if args.evidence_git:
                    data = git(args.evidence_git, "show", args.evidence_sha + ":" + name)
                else:
                    path = (args.sources / name).resolve()
                    check(path.is_relative_to(args.sources.resolve()), "Source outside trusted tree")
                    data = path.read_bytes()
                if args.proof_git:
                    check(data == git(args.proof_git, "show", head + ":proofs/" + identifier + ".lean"),
                          "Actual committed proof bytes differ")
                verified[identifier] = check_one(z, entry, prep["proofs"][identifier], summ["proofs"][identifier],
                                                 data, {**pins, "formal_commit":FORMAL})
            except (ValueError, KeyError, OSError, TypeError, subprocess.SubprocessError) as error:
                failed[identifier] = str(error)
        counts_match = (type(summ.get("accepted")) is int and summ["accepted"] == len(verified) and
                        summ.get("all_passed") is (not failed))
        return {**pins, "verified_count":len(verified), "verified":verified, "failed":failed,
                "summary_counts_match":counts_match, "all_passed":not failed and counts_match}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("zip", type=Path)
    parser.add_argument("--manifest", required=True, type=Path, help="Exact trusted batch/current.json")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--sources", type=Path, help="Trusted source tree containing the manifest's relative paths")
    group.add_argument("--evidence-git", type=Path, help="Local Git repository containing the exact W154 commit and proof blobs")
    parser.add_argument("--evidence-sha", required=True)
    parser.add_argument("--base", required=True)
    parser.add_argument("--proof-commit")
    parser.add_argument("--proof-git", type=Path, help="Verify the actual proof commit tree, parent, diff and source bytes offline")
    parser.add_argument("--artifact-sha256", help="Expected digest from the GitHub Actions artifacts API")
    parser.add_argument("--run-id")
    parser.add_argument("--run-attempt")
    parser.add_argument("--canonical-git", type=Path, help="Derive official tool Git blob pins from this local upstream base")
    try:
        report = audit(parser.parse_args())
        print(json.dumps(report, indent=2))
        sys.exit(0 if report["all_passed"] else 1)
    except (ValueError, KeyError, OSError, TypeError, zipfile.BadZipFile, subprocess.SubprocessError) as error:
        print(f"Receipt audit failed: {error}", file=sys.stderr)
        sys.exit(1)
