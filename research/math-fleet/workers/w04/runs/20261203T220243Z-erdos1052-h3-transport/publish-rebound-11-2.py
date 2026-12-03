#!/usr/bin/env python3
"""Manual exact-commit handoff. Default is offline packet inspection."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from urllib.parse import quote

HERE = Path(__file__).resolve().parent
PACKET = HERE / "packet"
TARGET = "Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1.H2.R1.H3"
PROOF = "proofs/" + TARGET + ".lean"
REDUCTION = TARGET.rsplit(".", 1)[0]
IMPORT = "OMAReductions.R_" + REDUCTION.replace(".", "_")
STATEMENT = "OMA." + IMPORT.split(".", 1)[1] + ".H3"
HEAD = "c70e934a2b4605746b8c467079ff16b3a13d48e2"
BASE = "fc3b32490b13830828225e2c908b8b77b3d5c074"
TREE = "7d2d253bf4e22854f2b5e6bbaa1655dd55fd690a"
BLOB = "842159e2f3c82cd74ea028bdf4c43f8f0d5d7acf"
PROOF_HASH = "c1b93e13b996fa2ab6e5442e7478d5fcfad9d9d500759775fd67fa9137f20360"
INPUT_HASH = "f947f018ceee1d5fec9e302e8a4515376319ea640699b56106f03b39e6261e67"
CHECKER_HASH = "28dd2e8934f27c1029a5b8a24637c8c8082c22171a6688e9ca36c373f9854fcf"
TERMINAL_HASH = "813fb85f2200b03988d6bbccc1fa88839e428253444b0fbba052026d79494986"
VERDICT_HASH = "639468cbf8fb23753601ac7d3479e5c9a3009b29d5d55baf6f8ac8a13ed47fbd"
PACKET_HASH = "09a75484f9e2e4058a2eed765328f54b26b8eba63b8487b5346d47eef0ca4285"
RUN = "w04-20261203T2202-brave-h3-3a0c62df"
OWNER = "tharunekam"
UPSTREAM = "lefttosolve2/open-math-agents"
FORK = OWNER + "/open-math-agents"
BRANCH = "math-fleet/proof/" + hashlib.sha256(TARGET.encode()).hexdigest()
REF = "refs/heads/" + BRANCH
TITLE = "[batch] Erdős 1052 H3 recovery"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def match(obj, fields, label):
    for key, value in fields.items():
        actual = obj.get(key)
        require(type(actual) is type(value) and actual == value, label + " mismatch for " + key)


def run(args, cwd=None):
    env = dict(os.environ, GIT_NO_REPLACE_OBJECTS="1", GH_HOST="github.com", GH_PROMPT_DISABLED="1")
    return subprocess.check_output(args, cwd=cwd, env=env, timeout=120)


def git(repo, *args):
    return run(["git", "-C", str(repo), *args]).decode().strip()


def api(path, *args):
    return run(["gh", "api", "--hostname", "github.com", "--method", "GET", path, *args])


def inspect_packet():
    raw = (PACKET / "manifest.json").read_bytes()
    require(sha(raw) == PACKET_HASH, "packet manifest changed")
    for name, details in json.loads(raw)["files"].items():
        contents = (PACKET / name).read_bytes()
        match(details, {"bytes": len(contents), "sha256": sha(contents)}, "packet " + name)
    manifest = json.loads((PACKET / "inputs.json").read_bytes())
    match(manifest, {"head_sha": HEAD, "tree_sha": TREE, "parents": [BASE]}, "manifest")
    require(len(manifest["files"]) == 109, "wrong manifest count")
    require("author parker-spec <parker@poseidonaero.com> 1796045808 -0800" in
            (PACKET / "commit.raw").read_text().splitlines(), "original author missing")
    require(BRANCH.endswith("8010eff7cd55a1bb017802c62de410e6bbd6e8c55dc51cd31bf792015cabd455"),
            "destination branch changed")
    return manifest


def read_immutable(url):
    require(isinstance(url, str), "missing immutable evidence URL")
    m = re.fullmatch(r"https://github\.com/tharunekam/math-work/blob/([0-9a-f]{40})/([A-Za-z0-9_./-]+)", url)
    require(m and all(s not in ("", ".", "..") for s in m[2].split("/")), "invalid evidence URL")
    return api("repos/tharunekam/math-work/contents/" + quote(m[2], safe="/") + "?ref=" + m[1],
               "-H", "Accept: application/vnd.github.raw+json")


def validate_evidence(cfg, terminal_raw, verdict_raw):
    require(cfg.get("terminal_sha256") == TERMINAL_HASH and sha(terminal_raw) == TERMINAL_HASH and
            sha(verdict_raw) == VERDICT_HASH,
            "terminal digest differs")
    term, verdict = json.loads(terminal_raw), json.loads(verdict_raw)
    match(term, {"raw_verdict": "accepted", "exit_code": 0, "wrapper_exit_code": 0, "source_author": "parker-spec",
                 "source_PR": 108944, "source_path": PROOF, "proof_bytes": 8318, "proof_sha256_before": PROOF_HASH,
                 "proof_sha256_after": PROOF_HASH, "checker_sha256": CHECKER_HASH, "executed_git_head_before": HEAD,
                 "executed_git_head_after": HEAD, "execution_tree_sha": TREE, "execution_parents": [BASE],
                 "inputs_before_sha256": INPUT_HASH, "inputs_after_sha256": INPUT_HASH, "checked_input_count": 109,
                 "target": STATEMENT, "theorem": "OMA.solution", "nonce_authenticated": True, "guard_reached": True,
                 "qualified_guard": "example : _root_." + STATEMENT + " := _root_.OMA.solution",
                 "candidate_compiler_started": True, "candidate_compiler_exit_code": 0}, "terminal")
    match(term["files_sha256"], {"verdict.json": sha(verdict_raw), "inputs-before.json": INPUT_HASH,
                                 "inputs-after.json": INPUT_HASH}, "terminal files")
    match(verdict, {"file": PROOF, "target": STATEMENT, "theorem": "OMA.solution", "type": "step",
                    "imports": IMPORT, "verdict": "accepted", "ok": True, "polarity": "proof"}, "stock verdict")
    require(isinstance(term["actual_axioms"], list) and set(term["actual_axioms"]) <= ALLOWED,
            "missing or disallowed actual axioms")
    require(type(term["elapsed_seconds"]) in (float, int) and term["elapsed_seconds"] > 0, "missing elapsed time")
    return term


def body_for(cfg, term):
    return (HERE / "PR_BODY.template.md").read_text().format(
        target=TARGET, base=BASE, reduction=REDUCTION, statement=STATEMENT, elapsed=term["elapsed_seconds"],
        axioms=", ".join("`" + ax + "`" for ax in term["actual_axioms"]) or "no axioms",
        verdict_url=cfg["verdict_url"], terminal_url=cfg["terminal_url"], terminal_hash=cfg["terminal_sha256"],
        head=HEAD, proof=PROOF_HASH)


def dt(value):
    parsed = datetime.fromisoformat(value.replace("Z", "+00:00"))
    require(parsed.tzinfo is not None, "timestamp lacks timezone")
    return parsed


def live_guard(cfg, phase, current_tip):
    state = json.loads(api("repos/tharunekam/math-work/contents/research/math-fleet/CONTROL.json?ref=math-fleet-control",
                           "-H", "Accept: application/vnd.github.raw+json"))
    now = datetime.now(timezone.utc)
    worker, target = state["workers"]["w04"], state["targets"][TARGET]
    match(worker, {"generation": 11}, "worker")
    match(target, {"generation": 2}, "target")
    lease = {"run_id": RUN, "worker_generation": 11, "target": TARGET}
    match(worker["lease"], lease, "worker lease")
    match(target["lease"], {**lease, "worker": "w04", "target_generation": 2}, "target lease")
    require(min(dt(obj["lease"]["expires_at"]) for obj in (worker, target)) > now, "expired lease")
    rec = target["record"]
    match(rec, {"owner": "w04", "stage": "official_checked"}, "coordinator record")
    ev = rec["evidence"]
    match(ev["artifact"], {"kind": "exact_target_proof", "target_id": TARGET, "path": PROOF, "head_sha": HEAD,
                          "proof_sha256": PROOF_HASH}, "recorded artifact")
    match(ev["official_local"], {"verdict": "accepted", "head_sha": HEAD, "proof_sha256": PROOF_HASH}, "recorded check")
    review = ev["independent_review"]
    match(review, {"verdict": "pass", "proof_sha256": PROOF_HASH}, "independent review")
    require(ev["official_local"].get("report_ref") and review.get("report_ref") and
            review.get("reviewer_id") not in (None, "", "w04"), "missing coordinator evidence")
    nonce = cfg.get("publish_nonce")
    require(isinstance(nonce, str) and len(nonce) >= 16, "missing authorized intent nonce")
    intent = target["publish_intent"]
    match(intent, {**lease, "target_generation": 2, "worker": "w04", "state": "authorized", "nonce": nonce,
                   "head_sha": HEAD, "branch": BRANCH, "proof_sha256": PROOF_HASH}, "live intent")
    expires = dt(intent["expires_at"])
    require(now < expires and not intent.get("repair_pr_url"), "intent expired or requires prior-PR repair")
    # The active W04 owner records the existing cross-author eligibility audit for this action.
    audit = cfg["priority_review"][phase]
    require(isinstance(audit, dict), "missing W04 publication-time priority readback for " + phase)
    match(audit, {"target": TARGET, "head_sha": HEAD, "nonce": nonce, "canonical_tip": current_tip,
                  "canonical_target_ancestors_clear": True, "prerequisites_merged": True, "site_filing_clear": True,
                  "all_author_pr_overlap_clear": True}, "priority review")
    reviewed = dt(audit["checked_at"])
    require(reviewed <= now and (now - reviewed).total_seconds() <= 600 and audit.get("evidence_ref"),
            "missing or stale priority evidence")
    return state["revision"]


def check_remote(repo):
    allowed = {"https://github.com/" + FORK, "https://github.com/" + FORK + ".git",
               "git@github.com:" + FORK + ".git", "ssh://git@github.com/" + FORK + ".git"}
    for args in [("get-url", "--all", "origin"), ("get-url", "--push", "--all", "origin")]:
        require(git(repo, "remote", *args) in allowed, "origin must name solely the authorized fork")
    require(json.loads(api("user"))["login"] == OWNER, "expected owner GitHub CLI session")


def tip(repo):
    result = git(repo, "ls-remote", "--refs", "https://github.com/" + UPSTREAM + ".git", "refs/heads/main")
    value = result.split()
    require(len(value) == 2 and re.fullmatch("[0-9a-f]{40}", value[0]) and value[1] == "refs/heads/main",
            "no unique advertised upstream main")
    return value[0]


def fork_ref(repo):
    listing = git(repo, "ls-remote", "--refs", "origin", REF)
    require(listing in ("", HEAD + "\t" + REF), "different or ambiguous fork branch")
    return bool(listing)


def pulls():
    pages = json.loads(api("repos/" + UPSTREAM + "/pulls", "--paginate", "--slurp", "-f", "base=main", "-f", "state=all",
                           "-f", "head=" + OWNER + ":" + BRANCH, "-F", "per_page=100"))
    return [pr for page in pages for pr in page]


def existing_pr(rows, body):
    require(len(rows) == 1, "multiple matching PRs need reconciliation")
    pr = rows[0]
    match(pr, {"state": "open", "title": TITLE, "draft": False}, "existing PR")
    require(pr["head"]["repo"]["full_name"] == FORK and pr["head"]["ref"] == BRANCH and pr["head"]["sha"] == HEAD
            and pr["base"]["repo"]["full_name"] == UPSTREAM and pr["base"]["ref"] == "main" and
            pr["user"]["login"] == OWNER and pr["body"].replace("\r\n", "\n").rstrip() == body.rstrip(),
            "unexpected PR ownership, head, base or credited body")
    pages = json.loads(api(f"repos/{UPSTREAM}/pulls/{pr['number']}/files", "--paginate", "--slurp"))
    files = [f for page in pages for f in page]
    require(len(files) == 1, "PR contains more or fewer than one path")
    match(files[0], {"filename": PROOF, "status": "added", "sha": BLOB}, "PR file")
    return {"pr": pr["html_url"], "head": HEAD, "file": PROOF, "blob": BLOB, "state": "open"}


def reconcile(repo):
    check_remote(repo)
    listing = git(repo, "ls-remote", "--refs", "origin", REF)
    rows = pulls()
    return {"fork_ref": listing or None, "expected_listing": HEAD + "\t" + REF, "exact_prs": [
        {"url": p["html_url"], "state": p["state"], "merged_at": p["merged_at"], "head": p["head"]["sha"],
         "fork": (p["head"].get("repo") or {}).get("full_name"), "base": p["base"]["ref"]} for p in rows]}


def publish(cfg, cmd, repo, body):
    check_remote(repo)
    check = json.loads(run([sys.executable, "-B", str(PACKET / "restore_candidate.py"), str(repo)]))
    match(check, {"commit": HEAD, "parent": BASE, "root_tree": TREE, "proof_blob": BLOB}, "restoration")
    present, rows = fork_ref(repo), pulls()
    if rows:
        require(present, "PR exists but fork ref is missing")
        return existing_pr(rows, body)
    if cmd == "push" and present:
        return {"fork_ref": HEAD, "verified": True, "exact_prs": 0}
    if cmd == "open-pr":
        require(present, "exact fork branch must be present")
    revision = live_guard(cfg, cmd, tip(repo))
    if cmd == "push":
        run(["git", "-c", "remote.origin.mirror=false", "push", "--no-follow-tags", "--force-with-lease=" + REF + ":", "origin", HEAD + ":" + REF], cwd=repo)
        require(fork_ref(repo), "missing fork branch on readback")
        return {"fork_ref": HEAD, "authorization_revision": revision}
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "body.md"
        path.write_text(body)
        out = run(["gh", "pr", "create", "--repo", UPSTREAM, "--base", "main", "--head", OWNER + ":" + BRANCH,
                   "--title", TITLE, "--body-file", str(path)], cwd=repo)
        print(out.decode().strip(), file=sys.stderr)
    require(fork_ref(repo), "missing exact fork branch after PR creation")
    return existing_pr(pulls(), body)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=["inspect", "body", "push", "open-pr", "reconcile"], nargs="?", default="inspect")
    p.add_argument("--activation", type=Path, default=HERE / "activation.template.json")
    p.add_argument("--repo", type=Path)
    args = p.parse_args()
    inspect_packet()
    local = HERE / "accepted-receipts"
    term = validate_evidence({"terminal_sha256": TERMINAL_HASH}, (local / "terminal-review.json").read_bytes(),
                             (local / "verdict.json").read_bytes())
    if args.action == "inspect":
        print(json.dumps({"packet": "verified", "candidate": HEAD, "author": "parker-spec",
                          "stock_verdict": term["raw_verdict"], "elapsed_seconds": term["elapsed_seconds"],
                          "actual_axioms": term["actual_axioms"], "enabled_by_default": False}, indent=2))
        return
    if args.action == "reconcile":
        require(args.repo and args.repo.is_dir(), "supply the owner’s existing fork clone via --repo")
        print(json.dumps(reconcile(args.repo.resolve()), indent=2))
        return
    cfg = json.loads(args.activation.read_bytes())
    require(cfg.get("enabled") is True and cfg.get("official_verdict") == "accepted",
            "publication disabled pending live coordinator authorization and fresh eligibility")
    term = validate_evidence(cfg, read_immutable(cfg["terminal_url"]), read_immutable(cfg["verdict_url"]))
    body = body_for(cfg, term)
    if args.action == "body":
        print(body, end="")
        return
    require(args.repo and args.repo.is_dir(), "supply the owner’s existing fork clone via --repo")
    print(json.dumps(publish(cfg, args.action, args.repo.resolve(), body), indent=2))


if __name__ == "__main__":
    try:
        main()
    except (KeyError, TypeError, ValueError, OSError, subprocess.SubprocessError) as exc:
        sys.exit(f"Stopped: {exc}. After any attempted remote write, run read-only reconciliation before retrying.")
