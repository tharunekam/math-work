"""Validate the recorded finite A116943 proof and its checks without running Lean."""
import argparse
import base64
import gzip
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


def verify_arithmetic(review):
    digits = [1]
    rows = []
    for n in range(49):
        m = sum(d * 5 ** i for i, d in enumerate(digits))
        require(m == 2 ** n, f"Digit reconstruction at {n}")
        if n >= 9:
            fours = [i for i in range(8) if m // 5 ** i % 5 == 4]
            threes = [i for i in range(7) if m // 5 // 5 ** i % 5 == 3]
            require(fours or threes, f"Closed Lean predicate at {n}")
            require(fours == [i for i, d in enumerate(digits[:8]) if d == 4], f"Four at {n}")
            require(threes == [i for i, d in enumerate(digits[1:8]) if d == 3], f"Three at {n}")
            count = digits.count(4) + digits[1:].count(3)
            rows.append([n, digits.copy(), fours, threes, count])
        next_digits, carry = [], 0
        for value in digits:
            carry, digit = divmod(2 * value + carry, 5)
            next_digits.append(digit)
        if carry:
            next_digits.append(carry)
        digits = next_digits
    expected = review["independent_arithmetic"]
    require(len(rows) == expected["count"] == 40, "Exponent range")
    serialized = json.dumps(rows, separators=(",", ":")).encode()
    require(digest(serialized) == expected["canonical_rows_sha256"], "Full digit and witness inventory")


def verify_prepublication():
    pre = read("PREPUBLICATION-1015.json")
    checks = pre["open_pr_snapshot"]
    raw = base64.b64decode((ROOT / (checks["complete_inventory_gzip"] + ".b64")).read_bytes().strip(),
                           validate=True)
    require(digest(raw) == checks["inventory_sha256"], "Inventory digest")
    rows = json.loads(gzip.decompress(raw))
    require(len(rows) == checks["all_open_count"] == 9, "Open PR count at snapshot")
    per_pr = [{k: v for k, v in row.items() if k != "filenames"} for row in rows]
    require(per_pr == checks["by_pr"], "Open PR heads and bases")
    require(sum(len(row["filenames"]) for row in rows) == checks["all_changed_filenames"] == 418,
            "PR filename count")
    for row in rows:
        require(len(row["filenames"]) == row["count"] == len(set(row["filenames"])), "PR file count")
        require(all("116943" not in path.casefold() for path in row["filenames"]), "PR family match")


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
    require(manifest["candidate_head"] == pins["candidate_head"] == clean["head"] ==
            receipt["candidate_head"] == guard["candidate_head"] == official_review["candidate_head"],
            "Immutable candidate head")
    require(manifest["sole_parent"] == clean["sole_parent"] == pins["base_head"] == receipt["base_head"],
            "Immutable parent")
    require(len(proof) == 1624 and digest(proof) == pins["proof_sha256"] ==
            guard["proof_sha256"] == receipt["source_sha256_after"] == review["submitted_file"]["sha256"],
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
    verify_arithmetic(review)
    verify_prepublication()
    if args.git_checkout is not None:
        verify_checkout(args.git_checkout, pins)
    print("Verified the 40 finite cases, official guard and verdict, and the recorded 418-file duplicate check.")


if __name__ == "__main__":
    main()
