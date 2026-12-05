"""Check a batch of registered reduction steps with the untouched upstream tools."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

EVIDENCE = Path("evidence")
CHECKER = Path("checker")
FORMAL = Path("formal")
RESULTS = Path("results")
REQUEST = "research/math-fleet/workers/w154/batch/current.json"
BUNDLE = EVIDENCE / Path(REQUEST).parent / "clean-submission.bundle"
BUNDLE_REF = "refs/heads/batch/erdos1052-valuation-83-11-dec05"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SCRIPTS = ("tools/proof_checkout.py", "tools/lint.py", "tools/check.sh", "tools/oma_stage.lean")
STEP = re.compile(r"([A-Za-z0-9][A-Za-z0-9_.'-]*\.R[0-9]{1,2})\.(H[1-4])")
SHA = re.compile(r"[a-f0-9]{40}")


def require(value, message):
    if not value:
        raise ValueError(message)


def git_bytes(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


def git(repo, *args):
    return git_bytes(repo, *args).decode().rstrip("\n")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def save(path, data):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    tmp.replace(path)


def output(key, value):
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as stream:
        print(f"{key}={value}", file=stream)


def target(entry):
    return f"proofs/{entry['id']}.lean"


def expected_target(identifier):
    parent, step = STEP.fullmatch(identifier).groups()
    return "OMA.R_" + re.sub(r"[^A-Za-z0-9]", "_", parent) + "." + step


def request():
    require(git(EVIDENCE, "rev-parse", "HEAD") == os.environ["GITHUB_SHA"], "Wrong W154 evidence head")
    data = git_bytes(EVIDENCE, "show", "HEAD:" + REQUEST)
    require(data == (EVIDENCE / REQUEST).read_bytes(), "The request differs from its Git blob")
    req = json.loads(data)
    require(SHA.fullmatch(req["upstream_base"]), "Invalid upstream base")
    if "submission_commit" in req:
        require(SHA.fullmatch(req["submission_commit"]), "Invalid submission commit")
    if "bundle_sha256" in req:
        require("submission_commit" in req and re.fullmatch(r"[0-9a-f]{64}", req["bundle_sha256"]),
                "The portable clean branch must specify its commit and archive hash")
    entries = req["entries"]
    require(isinstance(entries, list) and entries, "A nonempty list of entries is required")
    require(len({e["id"] for e in entries}) == len(entries), "Duplicate catalog ID")
    require(len({e["source_path"] for e in entries}) == len(entries), "Duplicate source path")
    for e in entries:
        require(STEP.fullmatch(e["id"]), "Invalid registered reduction step")
        p = e["source_path"]
        require(re.fullmatch(r"[A-Za-z0-9_./'-]+\.lean", p) and
                all(x not in {"", ".", ".."} for x in p.split("/")), "Invalid source path")
        require(re.fullmatch(r"[0-9a-f]{64}", e["sha256"]), "Invalid source SHA-256")
    return req


def source_data(entry):
    name = entry["source_path"]
    tree = git(EVIDENCE, "ls-tree", "HEAD", "--", name).partition("\t")[0].split()
    require(len(tree) == 3 and tree[0] in {"100644", "100755"} and tree[1] == "blob",
            f"Expected a regular Git source file: {name}")
    data = git_bytes(EVIDENCE, "cat-file", "blob", tree[2])
    require(digest(data) == entry["sha256"], f"Source digest mismatch: {name}")
    require(data == (EVIDENCE / name).read_bytes(), f"Source checkout differs: {name}")
    return data, tree[2]


def restore_bundle(req):
    require(git(CHECKER, "rev-parse", "HEAD") == req["upstream_base"], "Wrong canonical bundle base")
    data = BUNDLE.read_bytes()
    require(digest(data) == req["bundle_sha256"], "Wrong clean branch archive")
    path = BUNDLE.resolve()
    git(CHECKER, "bundle", "verify", path)
    require(git(CHECKER, "bundle", "list-heads", path) == req["submission_commit"] + " " + BUNDLE_REF,
            "Wrong branch advertised by bundle")
    git(CHECKER, "fetch", "--no-tags", path, BUNDLE_REF)
    require(git(CHECKER, "rev-parse", "FETCH_HEAD") == req["submission_commit"], "Fetched commit differs")
    git(CHECKER, "switch", "--detach", req["submission_commit"])


def prepare(req):
    base = req["upstream_base"]
    submitted = req.get("submission_commit")
    require(git(CHECKER, "rev-parse", "HEAD") == (submitted or base), "Wrong checker head")
    require(not git(CHECKER, "status", "--porcelain"), "Checker checkout was already dirty")
    if submitted:
        require(git(CHECKER, "show", "-s", "--format=%P", submitted) == base, "Wrong clean fork parent")
    proofs = {}
    for entry in req["entries"]:
        dest = target(entry)
        require(not git(CHECKER, "ls-tree", base, "--", dest), f"Already present at base: {dest}")
        data, blob = source_data(entry)
        folder = RESULTS / "proofs" / entry["id"]
        folder.mkdir(parents=True)
        (folder / "submitted.lean").write_bytes(data)
        if submitted:
            git(CHECKER, "restore", "--ignore-skip-worktree-bits", "--source=HEAD", "--worktree", "--", dest)
        else:
            (CHECKER / dest).parent.mkdir(exist_ok=True)
            (CHECKER / dest).write_bytes(data)
            git(CHECKER, "add", "--sparse", "--", dest)
        proofs[entry["id"]] = dict(entry, file=dest, source_blob=blob, bytes=len(data),
                                   expected_target=expected_target(entry["id"]))
    if not submitted:
        git(CHECKER, "-c", "user.name=Lean verifier", "-c", "user.email=math-fleet@users.noreply.github.com",
            "commit", "-m", "Verify registered batch proofs")
    head = git(CHECKER, "rev-parse", "HEAD")
    require(git(CHECKER, "show", "-s", "--format=%P", head) == base, "Wrong verification commit parent")
    diff = git(CHECKER, "diff", "--no-renames", "--name-status", base, head).splitlines()
    require(sorted(diff) == sorted("A\t" + e["file"] for e in proofs.values()), "Unexpected proof-only diff")
    for e in proofs.values():
        filepath = CHECKER / e["file"]
        require(not filepath.is_symlink() and digest(filepath.read_bytes()) == e["sha256"] and
                git(CHECKER, "rev-parse", "HEAD:" + e["file"]) == e["source_blob"], "Clean proof differs")
    require(not git(CHECKER, "status", "--porcelain"), "Checkout differs after preparation")
    formal = json.loads((CHECKER / "data/catalog.json").read_bytes())["meta"]["upstreamCommit"]
    require(SHA.fullmatch(formal), "Invalid formal-conjectures checkout pin")
    meta = {"evidence_commit":os.environ["GITHUB_SHA"], "upstream_base":base,
            "submission_commit":submitted, "proof_commit":head, "proof_tree":git(CHECKER, "rev-parse", "HEAD^{tree}"),
            "formal_commit":formal, "run_id":os.environ["GITHUB_RUN_ID"], "run_attempt":os.environ["GITHUB_RUN_ATTEMPT"],
            "canonical_diff":diff, "canonical_tools":{s:git(CHECKER, "rev-parse", base + ":" + s) for s in SCRIPTS},
            "proofs":proofs}
    save(RESULTS / "preparation.json", meta)
    output("formal_commit", formal)


def capture(folder, name, argv):
    start = time.monotonic()
    with (folder / (name + ".stdout")).open("wb") as out, (folder / (name + ".stderr")).open("wb") as err:
        rc = subprocess.run(argv, cwd=CHECKER, stdout=out, stderr=err, check=False).returncode
    save(folder / (name + "-command.json"), {"argv": argv, "exit_code": rc,
                                             "elapsed_seconds": round(time.monotonic()-start, 3)})
    return rc


def axiom_report(log):
    tail = re.split(r"(?m)^OMA_AUDIT_[0-9a-f]{32}$", log)
    require(len(tail) >= 2, "Missing official audit marker")
    lines = [s.strip() for s in tail[-1].splitlines() if "axioms" in s]
    require(len(lines) == 1, "Missing or ambiguous audit output")
    if lines[0] == "'OMA.solution' does not depend on any axioms":
        return []
    matched = re.fullmatch(r"'OMA\.solution' depends on axioms: \[([^\]]*)\]", lines[0])
    require(matched, "Unexpected axiom report")
    axioms = [x.strip() for x in matched[1].split(",") if x.strip()]
    require(set(axioms) <= ALLOWED, "Unapproved axiom in official audit output")
    return axioms


def check_file(e, folder, row):
    file = e["file"]
    row["proof_checkout_exit"] = capture(folder, "proof_checkout", ["python3", "-I", "tools/proof_checkout.py", file])
    row["lint_exit"] = capture(folder, "lint", ["python3", "-I", "tools/lint.py", file, "data/catalog.json"])
    verdict_path = (folder / "verdict.json").resolve()
    row["checker_exit"] = capture(folder, "checker", ["bash", "tools/check.sh", file, str(verdict_path)])
    raw = verdict_path.read_bytes()
    verdict = json.loads(raw)
    row.update(raw_verdict_sha256=digest(raw), official_verdict=verdict.get("verdict"), reason=verdict.get("reason"))
    require(all(row[k] == 0 for k in ("proof_checkout_exit", "lint_exit", "checker_exit")), "Canonical command failed")
    lint = json.loads((folder / "lint.stdout").read_bytes())
    expected = {"file":file, "type":"step", "problem":e["id"], "polarity":"proof",
                "theorem":"OMA.solution", "target":e["expected_target"]}
    for item in (lint, verdict):
        require(item.get("ok") is True and all(item.get(k) == v for k,v in expected.items()),
                "Lint or verdict differs from registered step")
    require(verdict.get("verdict") == "accepted", "Official verdict was not accepted")
    row["axioms"] = axiom_report(verdict["log"])
    require(digest((CHECKER / file).read_bytes()) == e["sha256"] and not git(CHECKER, "status", "--porcelain"),
            "Canonical source changed during verification")
    row["accepted"] = True


def verify(req):
    meta = json.loads((RESULTS / "preparation.json").read_bytes())
    require(git(CHECKER, "rev-parse", "HEAD") == meta["proof_commit"], "Checker head changed")
    require(git(FORMAL, "rev-parse", "HEAD") == meta["formal_commit"], "Wrong formal-conjectures head")
    manifests = (FORMAL / "lake-manifest.json").read_bytes()
    require(manifests == git_bytes(FORMAL, "show", "HEAD:lake-manifest.json"), "Package manifest differs")
    packages = {}
    for p in json.loads(manifests)["packages"]:
        actual = git(FORMAL / ".lake/packages" / p["name"], "rev-parse", "HEAD")
        require(actual == p["rev"], f"Wrong dependency head: {p['name']}")
        packages[p["name"]] = actual
    env = {"lean_version":(RESULTS / "lean-version.txt").read_text().strip(), "packages":packages,
           "formal_commit":meta["formal_commit"], "manifest_sha256":digest(manifests)}
    save(RESULTS / "environment.json", env)
    summary = {"proof_commit":meta["proof_commit"], "upstream_base":req["upstream_base"],
               "evidence_commit":meta["evidence_commit"], "submission_commit":req.get("submission_commit"),
               "run_id":meta["run_id"], "run_attempt":meta["run_attempt"], "expected":len(req["entries"]),
               "completed":0, "accepted":0, "all_passed":False, "proofs":{}}
    save(RESULTS / "summary.json", summary)
    for entry in req["entries"]:
        identifier = entry["id"]
        e = meta["proofs"][identifier]
        folder = RESULTS / "proofs" / identifier
        row = dict(e, accepted=False, proof_commit=meta["proof_commit"], upstream_base=meta["upstream_base"],
                   evidence_commit=meta["evidence_commit"], formal_commit=meta["formal_commit"],
                   run_id=meta["run_id"], run_attempt=meta["run_attempt"],
                   raw_verdict=f"proofs/{identifier}/verdict.json")
        try:
            check_file(e, folder, row)
        except (ValueError, OSError, KeyError, subprocess.SubprocessError) as error:
            row["error"] = str(error)
        save(folder / "receipt.json", row)
        summary["proofs"][identifier] = row
        summary["completed"] += 1
        summary["accepted"] += int(row["accepted"])
        save(RESULTS / "summary.json", summary)
        print(f"{identifier}: {row.get('error', 'accepted')}", flush=True)
    summary["all_passed"] = summary["accepted"] == summary["expected"]
    save(RESULTS / "summary.json", summary)
    require(summary["all_passed"], f"{summary['accepted']} of {summary['expected']} proofs accepted")


if __name__ == "__main__":
    req = request()
    stage = sys.argv[1]
    if stage == "request":
        RESULTS.mkdir(exist_ok=True)
        (RESULTS / "request.json").write_bytes((EVIDENCE / REQUEST).read_bytes())
        portable = "bundle_sha256" in req
        remote_fork = bool(req.get("submission_commit")) and not portable
        output("restore_bundle", "true" if portable else "false")
        output("submission_repository", ("tharunekam" if remote_fork else "lefttosolve2") + "/open-math-agents")
        output("checkout_commit", req["submission_commit"] if remote_fork else req["upstream_base"])
    elif stage == "restore-bundle":
        restore_bundle(req)
    elif stage == "prepare":
        prepare(req)
    elif stage == "verify":
        verify(req)
    else:
        raise ValueError("Unknown verification stage")
