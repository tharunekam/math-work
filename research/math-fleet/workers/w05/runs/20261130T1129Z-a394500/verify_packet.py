"""Validate the recorded finite A394500 proof and its checks without running Lean."""
import argparse
import base64
import ast
from math import isqrt
import re
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent


def require(test, description):
    if not test:
        raise ValueError(description)


def read(name):
    return json.loads((ROOT / name).read_bytes())


def digest(data):
    return sha256(data).hexdigest()


def git_blob(data):
    return sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def verify_manifest():
    manifest = read("PACKET-MANIFEST.json")
    entries = manifest["files_excluding_this_manifest"]
    actual = {str(f.relative_to(ROOT)) for f in ROOT.rglob("*") if f.is_file()}
    require(actual == set(entries) | {"PACKET-MANIFEST.json"}, "File set differs from the allowlist")
    for name, entry in entries.items():
        data = (ROOT / name).read_bytes()
        require((len(data), digest(data), git_blob(data)) ==
                (entry["bytes"], entry["sha256"], entry["git_blob"]), name)
    return manifest


def verify_arithmetic(review, proof):
    tables = re.findall(rb"^  (\[[0-9, ]+\])\.getD [it]\.val 2$", proof, flags=re.MULTILINE)
    require(len(tables) == 2, "Source tables")
    primes, divisors = [ast.literal_eval(raw.decode()) for raw in tables]
    expected = read("PREFLIGHT.json")["math"]
    require(primes == expected["prime_choices"] and divisors == expected["square_divisor_bases"],
            "Exact finite choices")
    require(len(primes) == 11 and len(divisors) == 7 and min(divisors) > 1, "Finite index ranges")
    require(all(p > 1 and all(p % d for d in range(2, isqrt(p) + 1)) for p in primes), "Primality")
    cover = {n: [] for n in range(25, 301)}
    for i, p in enumerate(primes):
        for t, q in enumerate(divisors):
            for n in range(p + q * q, 301, q * q):
                if n >= 25:
                    cover[n].append(i * len(divisors) + t)
    require(all(cover.values()), "All 276 source cases must have a positive square multiple")
    actual = bytes(min(cover[n]) for n in range(25, 301))
    require(actual == base64.b64decode(expected["pair_bytes_base64"], validate=True), "Witness bytes")
    require(digest(actual) == review["independent_arithmetic"]["least_pairs_sha256"], "Witness digest")
    require(sum(len(rows) for rows in cover.values()) == 1245, "Prime-and-square certificates")


def verify_checkout(checkout, pins):
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_ALLOW_PROTOCOL="file")

    def git(*args):
        return subprocess.check_output(["git", "-C", str(checkout), *args], env=env)

    head, path = pins["candidate_head"], pins["proof_path"]
    require(git("show", "-s", "--format=%P", head).decode().strip() == pins["base_head"], "Commit parent")
    require(git("rev-parse", head + "^{tree}").decode().strip() == pins["candidate_tree"], "Commit tree")
    changes = git("diff-tree", "--no-commit-id", "--name-status", "-r", "--no-renames", head)
    require(changes.decode().strip() == "A\t" + path, "Sole proof addition")
    require(git("show", head + ":" + path) == (ROOT / path).read_bytes(), "Committed proof contents")
    for group in ("checker_git_blobs", "data_git_blobs", "merged_import_blobs"):
        for name, expected in pins[group].items():
            require(git("rev-parse", head + ":" + name).decode().strip() == expected, name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--git-checkout", type=Path)
    args = parser.parse_args()
    manifest = verify_manifest()
    pins = read("PINS.json")
    clean = read("CLEAN-HEAD-REVIEW.json")
    review = read("INDEPENDENT-FINITE-REVIEW.json")
    official_review = read("OFFICIAL-CLEAN-HEAD-REVIEW.json")
    guard = read("GUARD.json")
    receipt = read("OFFICIAL-RECEIPT.json")
    verdict = read("verdict.json")
    route = pins["proof_path"]
    proof = (ROOT / route).read_bytes()
    require(manifest["candidate_head"] == pins["candidate_head"] == clean["candidate_head"] ==
            receipt["candidate_head"] == guard["candidate_head"] == official_review["candidate_head"],
            "Immutable candidate head")
    require(manifest["sole_parent"] == clean["sole_parent"] == pins["base_head"] == receipt["base_head"],
            "Immutable parent")
    require(len(proof) == 1245 and digest(proof) == pins["proof_sha256"] ==
            guard["proof_sha256"] == receipt["source_sha256_after"] == review["source"]["sha256"],
            "Proof digest")
    require(git_blob(proof) == pins["candidate_git_blob"] == receipt["git_blob"], "Proof Git blob")
    for file, expected in pins["merged_import_blobs"].items():
        require(git_blob((ROOT / file).read_bytes()) == expected, file)
    footer = (ROOT / "ACTUAL-CHECKER-FOOTER.lean.txt").read_bytes()
    expected_footer = f"\nexample : _root_.{pins['statement']} := _root_.OMA.solution\n#print axioms OMA.solution\n"
    require(footer.decode() == guard["guard_utf8"] == expected_footer, "Actual root-qualified footer")
    require(digest(proof + footer) == guard["checked_input_sha256"] == receipt["checked_input_sha256"],
            "Actual compiler input digest")
    require(verdict["verdict"] == receipt["verdict"] == "accepted" and receipt["exit_code"] == 0,
            "Official acceptance")
    require(verdict["target"] == pins["statement"] and verdict["theorem"] == "OMA.solution" and
            verdict["imports"] == pins["module"] and verdict["errors"] == [], "Official theorem and import")
    require(digest((ROOT / "verdict.json").read_bytes()) == receipt["verdict_sha256"], "Verdict digest")
    log = (ROOT / "official-compiler-output.log").read_text().strip()
    require(log == verdict["log"] == "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]",
            "Axiom trace")
    verify_arithmetic(review, proof)
    if args.git_checkout is not None:
        verify_checkout(args.git_checkout, pins)
    print("Verified all 276 cases, the clean-head source binding, the exact guard and the accepted verdict.")


if __name__ == "__main__":
    main()
