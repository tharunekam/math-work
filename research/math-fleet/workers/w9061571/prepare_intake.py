"""Prepare the existing publication manifest entry from the accepted clean-fork artifact."""

import argparse
import hashlib
import json
from pathlib import Path
import re


def read(path):
    return json.loads(path.read_bytes())


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git_blob(path):
    data = path.read_bytes()
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("receipt_commit")
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    if re.fullmatch(r"[0-9a-f]{40}", args.receipt_commit) is None:
        raise SystemExit("A complete receipt commit is required")

    directory = Path(__file__).resolve().parent
    accepted = directory / "accepted/fork"
    receipt = read(accepted / "replay-receipt.json")
    checks = read(directory / "official-checks.json")
    matching = [pin for pin in checks.values()
                if pin["role"] == "fork" and pin["run"] == receipt["run"]
                and pin["job"] == receipt["job"]]
    if len(matching) != 1:
        raise SystemExit("The accepted clean-fork run has no unique source binding")
    pin = matching[0]
    binding = read(directory / pin["manifest"])
    source = directory / pin["source"]
    if receipt["worker_commit"] != pin["worker"] or receipt["base"] != pin["base"]:
        raise SystemExit("The accepted run differs from its immutable checker inputs")
    verdict_path = accepted / "verdict.json"
    verdict = read(verdict_path)
    expected = {
        "file": "proofs/oeis-a262982.R2.H1.lean",
        "target": "OMA.R_oeis_a262982_R2.H1",
        "theorem": "OMA.solution",
        "type": "step",
        "ok": True,
        "errors": [],
    }
    if not all(receipt.get(key) == value and verdict.get(key) == value for key, value in expected.items()):
        raise SystemExit("The genuine artifact does not certify the registered proposition")
    if verdict.get("verdict") != "accepted" or verdict.get("prerequisite") != binding["parent_path"]:
        raise SystemExit("The original checker did not accept the registered prerequisite")
    if receipt["fork"] != binding["head"] or receipt["base"] != binding["base"]:
        raise SystemExit("The clean fork differs from the accepted fork")
    if receipt["source_git"] != git_blob(source) or receipt["source_git"] != binding["source_blob"]:
        raise SystemExit("The source differs from the accepted Git object")
    if receipt["source_sha256"] != sha256(source) or receipt["source_sha256"] != binding["source_sha256"]:
        raise SystemExit("The source differs from the accepted source digest")
    if receipt["verdict_sha256"] != sha256(verdict_path):
        raise SystemExit("The verdict differs from the verified artifact")
    if set(receipt["axioms"]) - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("The kernel report contains an unapproved axiom")

    book = read(args.manifest)
    paths = [item["path"] for item in book["files"]]
    if len(paths) != len(set(paths)):
        raise SystemExit("The existing publication manifest has duplicate paths")
    if binding["path"] in paths:
        raise SystemExit("The exact proof is already in the publication manifest")

    publication = "verification/oma-publication"
    worker = "research/math-fleet/workers/w9061571"
    item = {
        "path": binding["path"],
        "source": publication + "/" + binding["path"],
        "sha256": sha256(source),
        "receipt": publication + "/receipts/oeis-a262982.R2.H1.json",
        "receipt_sha256": sha256(verdict_path),
        "kind": "new proof",
        "blob": git_blob(source),
        "source_commit": receipt["worker_commit"],
        "source_branch": "research/math-fleet/w9061571",
        "source_path": worker + "/" + pin.get("publication_source", "certificate/" + binding["path"]),
        "checked_against": binding["base"],
        "formal_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
        "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
        "checker_run": f"https://github.com/tharunekam/math-work/actions/runs/{receipt['run']}/job/{receipt['job']}",
        "author_worker": "w9061571",
        "prerequisite_path": binding["parent_path"],
        "prerequisite_blob": binding["parent_blob"],
        "verified_clean_commit": binding["head"],
        "receipt_source_commit": args.receipt_commit,
        "receipt_source_path": worker + f"/stock/{receipt['run']}/verdict.json",
        "receipt_source_blob": git_blob(verdict_path),
    }
    book["files"].append(item)
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "source.lean").write_bytes(source.read_bytes())
    (args.output / "ready.json").write_text(json.dumps(book, indent=2, ensure_ascii=False) + "\n")
    (args.output / "row.json").write_text(json.dumps(item, indent=2) + "\n")
    print(json.dumps(item))


if __name__ == "__main__":
    main()
