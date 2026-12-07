"""Prepare a signed Green 14 release after verifying the needed prerequisite on main."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

from verify_receipt import MAC_BASE, MAC_FORK, MAC_ROLES, MAC_RUN, MAC_TARGET, MAC_WORKER, mac_execution

NAMESPACE = "research/math-fleet/workers/w9061560"
ARCHIVE = "verification/oma-publication"
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
PARENT = "1be1db069576aac9bbe0311415f2637c0dafa47b"
UPSTREAM = "https://github.com/lefttosolve2/open-math-agents.git"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def read(path):
    return json.loads(path.read_bytes())


def require(condition, why):
    if not condition:
        raise ValueError(why)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def main_head(repo):
    subprocess.run(["git", "-C", str(repo), "fetch", "--no-tags", "--filter=blob:none",
                    "--depth=1", UPSTREAM, "refs/heads/main"], check=True)
    return git(repo, "rev-parse", "FETCH_HEAD")


def paths_for_phase(repo, rev, binding, phase):
    files = binding["files"]
    target = binding["problem"]
    parent = "reductions/" + target.rsplit(".", 1)[0] + ".lean"
    reduction = "reductions/" + target + ".R1.lean"
    proof = "proofs/" + target + ".lean"
    leaves = ["proofs/" + target + ".R1.H" + str(i) + ".lean" for i in range(1, 5)]
    require(set(files) == {reduction, *leaves}, "unexpected registered sources")
    paths = [parent, proof, reduction, *leaves]
    tree = git(repo, "ls-tree", "-r", rev, "--", *paths)
    blobs = {}
    for line in tree.splitlines():
        header, path = line.split("\t", 1)
        mode, kind, value = header.split()
        require(mode == "100644" and kind == "blob", "unexpected upstream tree entry")
        blobs[path] = value
    require(blobs.get(parent) == PARENT, "registered original premise changed")
    require(proof not in blobs, "direct proof already landed")
    if phase == "reduction":
        require(reduction not in blobs, "reduction already landed; inspect its accepted identity")
        require(all(p not in blobs for p in leaves), "unexpected earlier canonical descendant")
        return [(reduction, parent, PARENT)]
    require(blobs.get(reduction) == files[reduction]["git_blob"],
            "required checked reduction has not landed verbatim on upstream main")
    if phase != "leaves":
        require(phase in {"H1", "H2", "H3", "H4"}, "unknown leaf source role")
        leaves = [leaf for leaf in leaves if leaf.endswith("." + phase + ".lean")]
    return [(p, reduction, blobs[reduction]) for p in leaves if p not in blobs]


def jobs_for_release(linux_jobs, binding, phase, macos_parent, accepted):
    if not macos_parent:
        return linux_jobs
    require(phase == "reduction", "Only the new reduction has native macOS roles")
    require(binding["base"] == MAC_BASE and binding["head"] == MAC_FORK
            and MAC_TARGET in binding["files"], "Wrong macOS source family")
    jobs = {}
    for phase_name, custody in [("initial", "worker"), ("fork", "clean-fork")]:
        source_worker, source_manifest, _ = MAC_ROLES[custody]
        record = read(accepted / phase_name / "reduction" / "replay-receipt.json")
        job, run, workflow, _ = mac_execution(custody, record["job"])
        jobs[phase_name] = {
            "run": run, "jobs": {"reduction": job}, "commit": workflow,
            "source_commit": source_worker, "custody": custody,
            "manifest_blob": source_manifest,
            "receipt_directory": f"{run}/{custody}/reduction",
        }
    return jobs


def checked_receipts(accepted, jobs, binding, role, file, spec):
    for phase in ("initial", "fork"):
        root = accepted / phase / role
        record = read(root / "replay-receipt.json")
        source = jobs[phase]
        require(record["file"] == file and record["git_blob"] == spec["git_blob"]
                and record["source_sha256"] == spec["sha256"]
                and record["source_bytes"] == spec["bytes"], "source mismatch")
        require(record["workflow_run"] == source["run"] and record["job"] == source["jobs"][role]
                and record["worker_commit"] == source["commit"] and record["base"] == binding["base"],
                "unrelated hosted result")
        require(record.get("fork_head") == (binding["head"] if phase == "fork" else None)
                and record["checker_exit"] == 0 and set(record["axioms"]) <= AXIOMS,
                "unverified stock result")
        if "custody" in source:
            require(record.get("execution_platform") == "macos-15-intel"
                    and record.get("platform_role") == source["custody"]
                    and record.get("source_worker_commit") == source["source_commit"]
                    and record.get("source_manifest_blob") == source["manifest_blob"]
                    and "enforced_memory_limit_bytes" in record
                    and record["enforced_memory_limit_bytes"] is None
                    and type(record.get("observed_rusage_children_maxrss_bytes")) is int
                    and record["observed_rusage_children_maxrss_bytes"] > 0,
                    "Native source or resource receipt mismatch")
        verdict = read(root / "verdict.json")
        require(verdict["file"] == file and verdict["ok"] and verdict["verdict"] == "accepted"
                and verdict["errors"] == [], "stock verdict missing")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("phase", choices=["reduction", "leaves", "H1", "H2", "H3", "H4"])
    p.add_argument("manifest", type=Path)
    p.add_argument("upstream_repo", type=Path)
    p.add_argument("accepted", type=Path)
    p.add_argument("receipt_commit")
    p.add_argument("output", type=Path)
    p.add_argument("--macos-parent", action="store_true",
                   help="Use the two pinned native original checker roles for the reduction")
    args = p.parse_args()
    require(re.fullmatch("[0-9a-f]{40}", args.receipt_commit), "invalid durable receipt commit")
    here = Path(__file__).resolve().parent
    worker = here.parent
    binding = read(worker / "partition/verification.json")
    jobs = jobs_for_release(read(here / "hosted-jobs.json"), binding, args.phase, args.macos_parent, args.accepted)
    require(binding["head"], "missing exact clean fork")
    upstream = main_head(args.upstream_repo)
    selected = paths_for_phase(args.upstream_repo, upstream, binding, args.phase)
    require(selected, "every selected child is already canonical")
    book = read(args.manifest)
    known = {r["path"] for r in book["files"]}
    require(len(known) == len(book["files"]), "duplicate path in previous manifest")
    require(not known.intersection(f for f, _, _ in selected), "already archived for signed delivery")
    sources = {}
    roles = {}
    for path, _, _ in selected:
        spec = binding["files"][path]
        data = (worker / "partition" / path).read_bytes()
        require(0 < len(data) == spec["bytes"] <= 524288 and digest(data) == spec["sha256"]
                and git_blob(data) == spec["git_blob"], "proof is not the checked source")
        role = "reduction" if path.startswith("reductions/") else Path(path).stem.rsplit(".", 1)[1]
        checked_receipts(args.accepted, jobs, binding, role, path, spec)
        sources[path] = data
        roles[path] = role
    outputs = {}
    for path, prerequisite, prerequisite_blob in selected:
        role = roles[path]
        spec = binding["files"][path]
        final = (args.accepted / "fork" / role / "verdict.json").read_bytes()
        require(json.loads(final).get("prerequisite") == prerequisite, "stock prerequisite mismatch")
        source_path = ARCHIVE + "/" + path
        receipt_path = ARCHIVE + "/receipts/" + Path(path).stem + ".json"
        run = jobs["fork"]["run"]
        job = jobs["fork"]["jobs"][role]
        source_commit = jobs["initial"].get("source_commit", jobs["initial"]["commit"])
        receipt_directory = jobs["fork"].get("receipt_directory", f"{run}/{role}")
        book["files"].append(dict(
            path=path, source=source_path, receipt=receipt_path, sha256=spec["sha256"],
            blob=spec["git_blob"], receipt_sha256=digest(final),
            kind="new reduction" if role == "reduction" else "new proof",
            author_worker="w9061560", source_branch="research/math-fleet/w9061560",
            source_commit=source_commit, source_path=NAMESPACE + "/partition/" + path,
            checked_against=binding["base"], verified_clean_commit=binding["head"],
            prerequisite_path=prerequisite, prerequisite_blob=prerequisite_blob,
            prerequisite_main_at_preparation=upstream, formal_commit=FORMAL, mathlib_commit=MATHLIB,
            checker_run=f"https://github.com/tharunekam/math-work/actions/runs/{run}/job/{job}",
            receipt_source_commit=args.receipt_commit,
            receipt_source_path=f"{NAMESPACE}/stock/{receipt_directory}/verdict.json",
            receipt_source_blob=git_blob(final)))
        outputs[source_path] = sources[path]
        outputs[receipt_path] = final
    outputs[ARCHIVE + "/ready.json"] = (json.dumps(book, indent=2, ensure_ascii=False) + "\n").encode()
    for path, data in outputs.items():
        out = args.output / path
        out.parent.mkdir(exist_ok=True, parents=True)
        out.write_bytes(data)
    print(json.dumps({"phase":args.phase, "upstream":upstream, "files":[x[0] for x in selected]}))


if __name__ == "__main__":
    main()
