"""Assemble exactly one verified W844 representation for the existing publisher."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

ID = "OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4"
WORKER = "research/math-fleet/workers/w844"
PARENT = "reductions/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.lean"
PARENT_BLOB = "ef16c23edab3e656240a53630b59f6b570b7de88"
FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
ROOT = "verification/oma-publication"


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_id(kind, raw):
    header = f"{kind} {len(raw)}\0".encode()
    return hashlib.sha1(header + raw).hexdigest()


def write_exact(path, content):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists() and path.read_bytes() != content:
        raise ValueError(f"Existing intake contents differ at {path}")
    path.write_bytes(content)


def routes():
    return {
        "direct": (WORKER + "/direct", ["proofs/" + ID + ".lean"]),
        "exact": (WORKER + "/direct/exact", ["proofs/" + ID + ".lean"]),
        "split-first": (WORKER, ["reductions/" + ID + ".R1.lean"] +
                        [f"proofs/{ID}.R1.H{n}.lean" for n in (1, 2)]),
        "split": (WORKER, ["reductions/" + ID + ".R1.lean"] +
                  [f"proofs/{ID}.R1.H{n}.lean" for n in range(1, 5)]),
    }


def validated(repo, prefix, envelopes):
    results = {}
    for record_file in envelopes:
        record = json.loads(record_file.read_bytes())
        path = record["target"]
        if path in results:
            raise ValueError(f"Two receipts supplied for {path}")
        f = record["files"]
        assert record["formal_conjectures"] == FC and record["mathlib"] == MATHLIB
        assert f["check.exit"].strip() == "0" and "4.33.1" in f["lean-version.txt"]
        raw = f["verdict.json"].encode()
        verdict = json.loads(raw)
        assert verdict["file"] == path and verdict["ok"] and verdict["verdict"] == "accepted"
        assert not verdict["errors"] and "kernel accepted" in verdict["reason"]
        blob = f["proof-blob.txt"].strip()
        source_path = prefix + "/" + path
        source = git(repo, "show", record["worker"] + ":" + source_path)
        assert git_id("blob", source) == blob and digest(source) == f["proof.sha256"].split()[0]
        clean = f["clean-commit.txt"].strip()
        assert git_id("commit", f["clean.commit"].encode()) == clean
        results[path] = dict(record=record, source_path=source_path, source=source, blob=blob,
                             verdict=verdict, raw=raw, checked=clean)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["archive", "intake"])
    parser.add_argument("representation", choices=routes())
    parser.add_argument("--worker-repo", required=True, type=Path)
    parser.add_argument("--envelopes", required=True, nargs="+", type=Path)
    parser.add_argument("--intake-repo", type=Path)
    parser.add_argument("--raw-archive-commit")
    parser.add_argument("--fork-repo", type=Path)
    parser.add_argument("--clean-commit")
    args = parser.parse_args()
    prefix, paths = routes()[args.representation]
    records = validated(args.worker_repo, prefix, args.envelopes)
    if set(records) != set(paths):
        raise ValueError("The stock receipts must cover exactly the selected representation")
    archive = WORKER + "/publication/raw/" + args.representation
    for path, row in records.items():
        stem = Path(path).stem
        raw_path = f"{archive}/{row['record']['workflow_run']}/{stem}.json"
        row["raw_path"] = raw_path
        expected = PARENT if path == paths[0] else paths[0]
        assert row["verdict"]["prerequisite"] == expected
        if args.mode == "archive":
            write_exact(args.worker_repo / raw_path, row["raw"])
            print(f"{raw_path}  {digest(row['raw'])}")
    if args.mode == "archive":
        return
    if not all((args.intake_repo, args.raw_archive_commit, args.fork_repo, args.clean_commit)):
        parser.error("intake requires the fresh intake checkout, archived raw commit and checked clean fork")
    clean = args.clean_commit
    bases = {item["record"]["base"] for item in records.values()}
    assert len(bases) == 1
    base = bases.pop()
    git(args.fork_repo, "merge-base", "--is-ancestor", base, clean)
    assert not git(args.fork_repo, "rev-list", "--merges", base + ".." + clean).strip()
    changes = git(args.fork_repo, "diff", "--name-only", base, clean).decode().splitlines()
    assert set(changes) == set(paths)
    assert git(args.fork_repo, "rev-parse", f"{clean}:{PARENT}").decode().strip() == PARENT_BLOB
    intake = args.intake_repo
    registry_path = intake / ROOT / "ready.json"
    registry = json.loads(registry_path.read_bytes())
    # Avoid re-enrolling any alternative, including reductions with their first child already signed.
    alternatives = set(routes()["split"][1] + routes()["direct"][1])
    if any(row["path"] in alternatives for row in registry["files"]):
        raise ValueError("A W844 representation already exists in the publisher intake")
    for path in paths:
        row = records[path]
        assert git(args.fork_repo, "show", clean + ":" + path) == row["source"]
        assert git(args.worker_repo, "show", args.raw_archive_commit + ":" + row["raw_path"]) == row["raw"]
        prereq = row["verdict"]["prerequisite"]
        prereq_blob = PARENT_BLOB if prereq == PARENT else records[prereq]["blob"]
        assert git(args.fork_repo, "rev-parse", clean + ":" + prereq).decode().strip() == prereq_blob
        checked_tree = row["record"]["files"]["clean.commit"].splitlines()[0].removeprefix("tree ")
        assert git(args.fork_repo, "rev-parse", clean + "^{tree}").decode().strip() == checked_tree
        assert row["record"]["base"] == base
        source = ROOT + "/" + path
        receipt = ROOT + "/receipts/" + Path(path).stem + ".json"
        write_exact(intake / source, row["source"])
        write_exact(intake / receipt, row["raw"])
        run = str(row["record"]["workflow_run"])
        registry["files"].append({
            "author_worker":"w844", "blob":row["blob"], "checked_against":row["checked"],
            "submission_commit":clean, "verified_tree":checked_tree,
            "checker_run":"https://github.com/tharunekam/math-work/actions/runs/"+run,
            "formal_commit":FC, "kind":"new reduction" if path.startswith("reductions/") else "new exact proof",
            "source_branch":"research/math-fleet/w844", "source_commit":row["record"]["worker"],
            "source_path":row["source_path"], "prerequisite_path":prereq, "prerequisite_blob":prereq_blob,
            "receipt_source_commit":args.raw_archive_commit, "receipt_source_path":row["raw_path"],
            "verified_clean_commit":row["checked"], "fork_ref_published":True, "path":path, "source":source,
            "sha256":digest(row["source"]), "receipt":receipt, "receipt_sha256":digest(row["raw"]),
        })
    if len(paths) > 1:
        registry.setdefault("submission_groups", []).append(paths)
    registry_path.write_text(json.dumps(registry, indent=2, ensure_ascii=False) + "\n")
    short = args.representation == "split-first"
    print("[batch] Certify three absolute prime counts for OEIS A247824" if short else
          "[batch] Prove five absolute prime-count bounds for OEIS A247824")
    if short:
        print("\nThe reduction separates the registered endpoint bounds into four parts. Its first two")
        print("parts establish π(28006150079)=1217243858, π(204778727327)=8190661670 and")
        print("π(555157672301)=21351698638. The two larger bounds remain open in this batch.")
    else:
        print("\nThis checks the five prime-count bounds in the registered endpoint lemma.")
        print("The counts at 28006150079, 204778727327, 555157672301, 11092009835083 and 30110134441897")
        print("are 1217243858, 8190661670, 21351698638, 382482495196 and 1003670521508, respectively.")
    print("The proof computes absolute quotient states and Category I sums, and checks the special-leaf terms.")
    print("\nKhai-Hoan Nguyen-Dang gave the counterexample to Zhi-Wei Sun's conjecture. @VestigeClub")
    print("formalized the endpoint reduction (#19510, #25375). This work adapts @tushargupta-hy's")
    print("segmented sieve and modular certificates (#167887, #168753, #188865).")
    print("\nClean submission commit", clean)
    print("Lean 4.33.1, Mathlib", MATHLIB, "and formal-conjectures", FC)
    for path in paths:
        row = records[path]
        print(f"\n- {path} at {row['blob']}. {row['verdict']['reason']}. "
              f"https://github.com/tharunekam/math-work/actions/runs/{row['record']['workflow_run']}")


if __name__ == "__main__":
    main()
