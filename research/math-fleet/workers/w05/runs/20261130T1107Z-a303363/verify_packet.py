"""Validate the recorded finite A303363 proof and its checks without running Lean."""
import argparse
import base64
import gzip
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
    rows = [[int(k) for k in line] for line in re.findall(
        rb"^  \| (\d+) => \((\d+), (\d+), (\d+), (\d+)\)$", proof, flags=re.MULTILINE)]
    require([row[0] for row in rows] == list(range(2, 42)), "The 40 source rows")
    ordinary = read("INDEPENDENT-SEMANTICS.json")["verification"]
    published = {n: (count, witness) for n, count, witness in ordinary["rows"]}
    full = []
    for n, *chosen in rows:
        solutions = set()
        for c in range(0, n.bit_length(), 2):
            for d in range(c, n.bit_length()):
                remainder = n - 2 ** c - 2 ** d
                if remainder < 0:
                    continue
                odd_squares_sum = 8 * remainder + 2
                for v in range(1, isqrt(odd_squares_sum // 2) + 1, 2):
                    residual = odd_squares_sum - v * v
                    w = isqrt(residual)
                    if w % 2 and w * w == residual:
                        x, y = (v - 1) // 2, (w - 1) // 2
                        solutions.add((x, y, c, d))
        ordered = sorted(solutions)
        count, first = published[n]
        require(len(ordered) == count and list(ordered[0]) == chosen == first, f"Representations at {n}")
        x, y, c, d = chosen
        total = x * (x + 1) // 2 + y * (y + 1) // 2 + 2 ** c + 2 ** d
        require(x <= y <= isqrt(2 * n) and c <= d < n.bit_length() and c % 2 == 0 and total == n,
                f"Exact filters and ranges at {n}")
        full.append([n, ordered])
    require(sum(len(s) for _, s in full) == 249, "Total representations")
    full_data = json.dumps(full, separators=(",", ":")).encode()
    require(digest(full_data) == review["numeric_check"]["full_solution_sha256"], "All 249 solutions")


def verify_family_delta():
    report = read("PRIOR-ART-ELIGIBILITY.json")["catalog_availability"]["complete_family_delta_after_initial_snapshot"]
    encoded = (ROOT / (report["artifact"] + ".gz.b64")).read_bytes().strip()
    raw = gzip.decompress(base64.b64decode(encoded, validate=True))
    require(digest(raw) == report["artifact_sha256"], "Family delta digest")
    delta = json.loads(raw)
    require(delta["base"] == report["base"] and delta["head"] == report["head"], "Delta endpoints")
    require(len(delta["commits"]) == delta["ahead"] == 33 and delta["behind"] == 0, "Commit coverage")
    paths = [f if isinstance(f, str) else f.get("filename", f.get("path")) for f in delta["files"]]
    require(len(paths) == len(set(paths)) == 233, "Changed files")
    require(all("303363" not in f.casefold() for f in paths), "Family-path absence in historical delta")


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
    require(len(proof) == 2564 and digest(proof) == pins["proof_sha256"] ==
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
    verify_family_delta()
    if args.git_checkout is not None:
        verify_checkout(args.git_checkout, pins)
    print("Verified all 40 witnesses and 249 representations, the historical family delta, the exact guard and the accepted verdict.")


if __name__ == "__main__":
    main()
