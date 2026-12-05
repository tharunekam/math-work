"""Publish a single explicitly requested, fast-forward W67 ownership transaction."""

import argparse
from datetime import datetime, timezone
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fleet_delta import scan_fleet
from plan_w67 import BASE, CATALOG_ID, LEGACY, OPS, PATHS, WORKER, git_blob, identifier, json_file, proposal, utc

REPO = "tharunekam/math-work"
REQUEST = BASE + "/atomic/request.json"
CENSUS = ".github/workflows/w67-pinned-pr-census.yml"
# This one successful workflow rebuilds the original run's missing shard and refreshes its tail.
RECOVERY_RUN = 47506128011
RECOVERY_WORKFLOW = ".github/workflows/w67-recover-47483022840.yml"
RECOVERY_HEAD = "3000b54575c6b7a61aeaea771c02f44e024d93c6"
RECOVERY_SUMMARY = "49386060a3cd34b8ba49c828af7d1c362c5d9f0d24dfbeacb4e59eb6608d256b"
RECOVERY_ARTIFACT = 15930317939
RECOVERY_ZIP = "49f56f5d07eb11eb135990b2e2e2a3dad5286b32e5212b8de8e805871d79b017"
ORIGINAL_MANIFEST = "4d1f70872d5921d6fb4283aa86b3229d16057e139fcd852ad6212de7c2fb7218"
SHA = re.compile("[a-f0-9]{40}")
DIGEST = re.compile("[a-f0-9]{64}")
LANES = "research/math-fleet/"


class YieldClaim(Exception):
    """The exact screen or lease no longer authorizes this transaction."""

    def __init__(self, findings):
        self.findings = findings if isinstance(findings, list) else [findings]
        super().__init__("; ".join(str(row["reason"]) for row in self.findings))


def guard(ref, reason, **detail):
    raise YieldClaim({"ref": ref, "reason": reason, **detail})


def ensure(repo, oids):
    """Materialize exact commit snapshots without relying on moving tracking refs."""
    wanted = sorted({sha for sha in oids if sha})
    if not wanted:
        return
    # Avoid triggering a separate promisor fetch on each missing object.
    rows = git(repo, "cat-file", "--batch-check=%(objecttype)",
               data=("".join(sha + "\n" for sha in wanted)).encode(),
               env={**os.environ, "GIT_NO_LAZY_FETCH":"1"}).stdout.splitlines()
    require(len(rows) == len(wanted), "Incomplete Git object check")
    missing = [sha for sha, kind in zip(wanted, rows) if kind != b"commit"]
    if missing:
        git(repo, "fetch", "--quiet", "--no-tags", "--no-write-fetch-head", "--depth=1",
            "--filter=blob:none", "origin", *missing)


def ancestor(repo, older, tip):
    if older == tip:
        return True
    ensure(repo, [older, tip])
    if not git(repo, "merge-base", "--is-ancestor", older, tip, allow_fail=True).returncode:
        return True
    # A shallow checkout may initially know only the tips. The two owned refs
    # normally advance a handful of commits during the transaction.
    git(repo, "fetch", "--quiet", "--no-tags", "--no-write-fetch-head", "--depth=64",
        "--filter=blob:none", "origin", tip)
    return not git(repo, "merge-base", "--is-ancestor", older, tip, allow_fail=True).returncode



def require(condition, message):
    if not condition:
        raise ValueError(message)


def exact_fields(data, names):
    require(isinstance(data, dict) and set(data) == set(names.split()), "Unexpected request fields")


def git(repo, *args, data=None, env=None, allow_fail=False):
    result = subprocess.run(["git", "-C", str(repo), *args], input=data,
                            capture_output=True, env=env, timeout=120)
    if result.returncode and not allow_fail:
        # No credential-helper or transport diagnostics enter the actions log.
        raise RuntimeError(f"Git {args[0]} failed with exit {result.returncode}")
    return result


def oid(repo, *args, **kwargs):
    raw = git(repo, *args, **kwargs).stdout.decode().strip()
    require(SHA.fullmatch(raw), "Git did not return a SHA-1 object ID")
    return raw


def advertised(repo):
    raw = git(repo, "ls-remote", "--refs", "origin", "refs/heads/" + OPS,
              "refs/heads/" + LEGACY, "refs/heads/" + LANES + "*").stdout.decode()
    heads = {}
    for line in raw.splitlines():
        head, ref = line.split("\t")
        require(ref.startswith("refs/heads/") and SHA.fullmatch(head), "Invalid ref advertisement")
        heads[ref.removeprefix("refs/heads/")] = head
    require(all(k in heads for k in PATHS), "Incomplete ref advertisement")
    return heads


def fleet_heads(heads):
    return {branch: head for branch, head in heads.items() if branch.startswith(LANES)}


def validate_fleet(heads):
    require(isinstance(heads, dict) and WORKER in heads and all(
        isinstance(b, str) and b.startswith(LANES) and isinstance(h, str) and SHA.fullmatch(h)
        for b, h in heads.items()), "Invalid screened worker head inventory")


def check_request(req, now):
    verb = req.get("operation")
    fields = "schema operation target proof_path run_id generation worker_parent"
    exact_fields(req, fields + (" expected foreground archive" if verb == "claim" else ""))
    require(req["schema"] == "w67-atomic-request-v2" and verb in ("claim", "heartbeat"),
            "Unexpected request schema or operation")
    identifier(req["target"], CATALOG_ID, "catalogue task")
    require(req["proof_path"] == "proofs/" + req["target"] + ".lean", "Target and screened proof path must match")
    require(re.fullmatch(r"w67-[a-z0-9]+(?:[.-][a-z0-9]+)*", req["run_id"])
            and len(req["run_id"]) <= 180 and SHA.fullmatch(req["worker_parent"]), "Invalid run ID or request parent")
    if verb == "heartbeat":
        require(type(req["generation"]) is int and req["generation"] > 0, "Heartbeat requires the owned generation")
        return
    require(req["generation"] is None, "A new claim must use null generation")
    exp = req["expected"]
    exact_fields(exp, "operations legacy fleet_heads")
    require(SHA.fullmatch(exp["operations"]) and SHA.fullmatch(exp["legacy"]), "Invalid screened registry head")
    validate_fleet(exp["fleet_heads"])
    screen = req["foreground"]
    exact_fields(screen, "screened_at valid_until site fleet submission_fork canonical_main")
    require(utc(screen["screened_at"]) <= now < utc(screen["valid_until"]),
            "Outside the initial screener's explicit validity interval")
    for key in ("site", "fleet", "submission_fork", "canonical_main"):
        item = screen[key]
        exact_fields(item, "clear evidence checked_at" + (" catalog_id proof_path" if key == "site" else ""))
        if key == "site":
            require(item["catalog_id"] == req["target"] and item["proof_path"] == req["proof_path"],
                    "The foreground catalogue attestation identifies a different exact target")
        require(item["clear"] is True and isinstance(item["evidence"], str) and item["evidence"].strip()
                and utc(item["checked_at"]) <= utc(screen["screened_at"]), "Incomplete foreground clearance")
    src = req["archive"]
    scoped = "scope_sha256" in src or "canonical_commit" in src
    exact_fields(src, "run attempt workflow_head summary_sha256" + (" scope_sha256 canonical_commit" if scoped else ""))
    if scoped:
        require(DIGEST.fullmatch(src["scope_sha256"]) and SHA.fullmatch(src["canonical_commit"]),
                "Invalid cohort digest or upstream canonical commit")
    require(all(type(src[k]) is int and src[k] > 0 for k in ("run", "attempt"))
            and SHA.fullmatch(src["workflow_head"]) and DIGEST.fullmatch(src["summary_sha256"]),
            "Invalid archive identity")


def verify_archive(req, metadata, raw):
    src = req["archive"]
    recovered = src["run"] == RECOVERY_RUN
    if recovered:
        require((src["attempt"], src["workflow_head"], src["summary_sha256"]) ==
                (1, RECOVERY_HEAD, RECOVERY_SUMMARY), "Unexpected recovery attempt, head or receipt")
    workflow = RECOVERY_WORKFLOW if recovered else CENSUS
    require((metadata["id"], metadata["run_attempt"], metadata["path"], metadata["head_branch"],
             metadata["head_sha"], metadata["status"], metadata["conclusion"], metadata["repository"]["full_name"])
            == (src["run"], src["attempt"], workflow, WORKER, src["workflow_head"], "completed", "success", REPO),
            "Archive was not produced by the specified successful worker workflow attempt")
    require(sha256(raw).hexdigest() == src["summary_sha256"], "Archive summary SHA-256 mismatch")
    summary = json.loads(raw)
    if recovered:
        require(summary["producer"] == {"run": 47479909902, "attempt": 1} and
                summary["base_heads_sha256"] == ORIGINAL_MANIFEST and summary["base_pairs"] == 142896 and
                summary["total_pairs"] == summary["base_pairs"] + summary["delta_pairs"] and
                summary["cohort"]["target_ids"] == ["Erdos165.erdos_165", "Erdos712.erdos_712"],
                "Recovery does not cover the original producer, membership and cohort")
    dynamic = summary["schema"] == "w67-combined-dynamic-tail-paths-v2"
    require(dynamic or summary["schema"] == "w67-combined-tail-paths-v1", "Unsupported filing census schema")
    require(dynamic == ("scope_sha256" in src and "canonical_commit" in src),
            "A dynamic census and its versioned request must agree on the cohort identity")
    if dynamic:
        cohort = summary["cohort"]
        rules = {"proof":"proofs/<id>.lean","direct_reduction":"reductions/<id>.R[1-9][0-9]*.lean",
                 "statement":"statements/<id>.lean"}
        require(cohort["scope_sha256"] == src["scope_sha256"] and cohort["canonical_commit"] == src["canonical_commit"]
                and req["target"] in cohort["target_ids"] and cohort["path_rules"] == rules,
                "The pinned cohort lacks the requested target or one of its three filing rules")
        canonical = summary["canonical_tree"]
        require(canonical["method"] == "git_tree" and set(canonical["directories"]) == {"proofs","reductions","statements"}
                and SHA.fullmatch(canonical["root"]), "Missing immutable canonical directory baseline")
        reduction = re.compile(r"reductions/" + re.escape(req["target"]) + r"\.R[1-9][0-9]*\.lean")
        require(not any(p == req["proof_path"] or reduction.fullmatch(p) for p in canonical["hits"]),
                "A canonical root proof or direct root reduction already exists")
    require(summary["repository"] == "lefttosolve2/open-math-agents" and summary["complete"] is True
            and summary["indexed_membership_complete"] is True and not summary["errors"]
            and not summary["membership_unresolved_prs"] and not summary["membership_error"]
            and summary["new_unresolved"] == [], "Incomplete upstream PR membership or path coverage")
    methods = summary["methods"]
    total, trees, diffs = summary["total_pairs"], methods.get("git_tree", 0), methods.get("complete_diff", 0)
    require(all(type(n) is int and n >= 0 for n in (total, trees, diffs)) and total == trees + diffs
            and set(methods) <= {"git_tree", "complete_diff", "unresolved"} and methods.get("unresolved", 0) == 0,
            "Version-bound tree and complete-diff counts do not cover every filing")
    if "filing_coverage_complete" in summary:
        gaps = summary["tree_gaps"]
        require(summary["filing_coverage_complete"] is True and summary["unresolved"] == [] and
                summary["full_tree_coverage_complete"] is (diffs == 0) and len(gaps) == diffs and
                all(isinstance(row, dict) and row.get("method") == "complete_diff" for row in gaps) and
                summary["new_tree_gaps"] == [row for row in gaps if row.get("origin") == "tail"],
                "The census contains unresolved or inconsistent filing evidence")
    else:
        # Legacy successful reports used complete exclusively for all-Git-tree coverage.
        require(diffs == 0 and summary["new_tree_gaps"] == [], "Historical census is missing full-tree evidence")
    target = summary["targets"].get(req["proof_path"])
    require(isinstance(target, dict) and (not dynamic or target.get("target_id") == req["target"]),
            "The archive never screened the requested exact target")
    require(target["tree_hits"] == [] and target["changed_file_hits"] == [],
            "Screened proof path was observed in upstream PRs")
    require(utc(summary["cutoff"]) <= utc(summary["finished_at"]) <= utc(req["foreground"]["screened_at"]),
            "The screen predates the archive verifier")
    binding = {"upstream_cutoff": summary["cutoff"], "filing_coverage": {
        "total_pairs": total, "git_tree": trees, "complete_diff": diffs, "unresolved": 0}}
    if recovered:
        binding["recovered_from"] = {"run": 47483022840, "attempt": 1, "base_pairs": 142896,
                                     "base_heads_sha256": ORIGINAL_MANIFEST, "artifact_id": RECOVERY_ARTIFACT}
    return binding


def archive_from_actions(req):
    src = req["archive"]
    run, attempt = src["run"], src["attempt"]
    meta = subprocess.check_output(["gh", "api", f"repos/{REPO}/actions/runs/{run}/attempts/{attempt}"],
                                   timeout=60)
    if run == RECOVERY_RUN:
        require(attempt == 1, "Unapproved recovery attempt")
        jobs = json.loads(subprocess.check_output(
            ["gh", "api", f"repos/{REPO}/actions/runs/{run}/attempts/{attempt}/jobs"], timeout=60))
        expected = {("repair", 145630702742, "completed", "success"), ("tail", 145645609471, "completed", "success")}
        require(jobs["total_count"] == len(jobs["jobs"]) == 2 and
                {(j["name"], j["id"], j["status"], j["conclusion"]) for j in jobs["jobs"]} == expected,
                "Recovery or tail job did not succeed")
        with tempfile.TemporaryFile() as archive:
            subprocess.run(["gh", "api", f"repos/{REPO}/actions/artifacts/{RECOVERY_ARTIFACT}/zip"],
                           stdout=archive, check=True, timeout=300)
            archive.seek(0)
            require(file_digest(archive, "sha256").hexdigest() == RECOVERY_ZIP, "Recovery artifact digest mismatch")
            with zipfile.ZipFile(archive) as bundle:
                member = "refreshed/summary.json"
                require(bundle.namelist().count(member) == 1, "Recovery summary missing or ambiguous")
                return json.loads(meta), bundle.read(member)
    with tempfile.TemporaryDirectory() as directory:
        subprocess.run(["gh", "run", "download", str(run), "-R", REPO, "--name",
                        f"w67-paths-through-tail-{run}-{attempt}", "--dir", directory],
                       check=True, timeout=300)
        raw = (Path(directory) / "combined/summary.json").read_bytes()
    return json.loads(meta), raw


def snapshot(repo, branch, head):
    path = PATHS[branch]
    return {"head": head, "tree": oid(repo, "rev-parse", head + "^{tree}"), "path": path,
            "blob": oid(repo, "rev-parse", head + ":" + path),
            "raw": git(repo, "show", head + ":" + path).stdout}


def commit_files(repo, root, snap, files, subject):
    # Each index starts from its own observed tree; no shared worktree/index mutation.
    index = Path(root) / git_blob(subject.encode() + snap.get("path", "").encode())
    env = {**os.environ, "GIT_INDEX_FILE": str(index),
           "GIT_AUTHOR_NAME": "github-actions[bot]", "GIT_COMMITTER_NAME": "github-actions[bot]",
           "GIT_AUTHOR_EMAIL": "41898282+github-actions[bot]@users.noreply.github.com",
           "GIT_COMMITTER_EMAIL": "41898282+github-actions[bot]@users.noreply.github.com"}
    git(repo, "read-tree", snap["tree"], env=env)
    for path, raw in files.items():
        blob = oid(repo, "hash-object", "-w", "--stdin", data=raw.encode(), env=env)
        require(blob == git_blob(raw.encode()), "Object hash differs from planned bytes")
        git(repo, "update-index", "--add", "--cacheinfo", "100644", blob, path, env=env)
    tree = oid(repo, "write-tree", env=env)
    commit = oid(repo, "commit-tree", tree, "-p", snap["head"], "-m", subject, env=env)
    require(oid(repo, "rev-parse", commit + "^") == snap["head"], "Non-fast-forward commit")
    changed = set(git(repo, "diff-tree", "--no-commit-id", "--name-only", "-r", "-z",
                      snap["head"], commit).stdout.decode().rstrip("\0").split("\0"))
    require(changed == set(files), "Unexpected changed path in a generated commit")
    return commit


def claim_path(req):
    return BASE + "/runs/" + req["run_id"] + "/CLAIM.json"


def read_claim(repo, req, worker_head):
    path = claim_path(req)
    if git(repo, "ls-tree", worker_head, "--", path).stdout:
        return json.loads(git(repo, "show", worker_head + ":" + path).stdout)
    return None


def registry_records(repo, req, heads, now, owned):
    """Read precisely the competing target, owner and lane records at these tips."""
    from agent_claims import live, legacy_status

    ensure(repo, [heads[OPS], heads[LEGACY]])
    snaps = {b: snapshot(repo, b, heads[b]) for b in (OPS, LEGACY)}
    tasks = json.loads(snaps[OPS]["raw"])["tasks"]
    legacy = json.loads(snaps[LEGACY]["raw"])
    targets = legacy["targets"]
    key = "lefttosolve:" + req["target"]
    exact = tasks.get(key)
    findings = []
    def finding(branch, reason):
        findings.append({"ref": branch, "to": heads[branch], "reason": reason})
    if owned:
        if not exact or (exact.get("run_id"), exact.get("worker"), exact.get("worker_branch"),
                exact.get("generation")) != (req["run_id"], "w67", WORKER, req["generation"]) or (
                exact.get("phase") not in ("work", "ready", "submitted") or not live(exact.get("expires_at"), now)):
            finding(OPS, "Exact target has no matching live W67 owner and generation")
        status = legacy_status(targets, req["target"], now)
        if status:
            finding(LEGACY, "Exact legacy target returned " + status)
    else:
        if exact is not None:
            finding(OPS, "Exact target already has an operations record")
        if req["target"] in targets:
            finding(LEGACY, "Exact target already has a legacy record")
    for name, row in tasks.items():
        if name != key and live(row.get("expires_at"), now) and (row.get("run_id") == req["run_id"]
                or row.get("worker") == "w67" or WORKER in (row.get("worker_branch"), row.get("branch"))):
            finding(OPS, "W67 or its run already owns " + name)
    for name, row in targets.items():
        for field in ("lease", "publish_intent"):
            owner = row.get(field) or {}
            active = (live(owner.get("expires_at"), now) if field == "lease" else owner.get("state") == "authorized")
            if name != req["target"] and active and (owner.get("worker") == "w67" or owner.get("run_id") == req["run_id"]):
                finding(LEGACY, "W67 or its run already holds a legacy " + field + " for " + name)
    worker_lease = (legacy.get("workers", {}).get("w67") or {}).get("lease") or {}
    if live(worker_lease.get("expires_at"), now):
        finding(LEGACY, "W67 already holds an active legacy worker lease")
    assigned = legacy.get("assignments", {}).get(req["target"])
    if assigned and assigned != "w67":
        finding(LEGACY, "The exact target has a legacy assignment to another worker")
    if findings:
        raise YieldClaim(findings)
    return snaps, exact


def worker_owner(repo, req, head, exact, now):
    from agent_claims import live

    prior = read_claim(repo, req, head)
    marker = json.loads(snapshot(repo, WORKER, head)["raw"]).get("new_problem_claim")
    if not prior or marker != prior or (prior.get("problem_id"), prior.get("run_id"), prior.get("worker"),
            prior.get("worker_branch"), prior.get("generation"), prior.get("status")) != (
            req["target"], req["run_id"], "w67", WORKER, req["generation"], "IN_PROGRESS"):
        guard(WORKER, "Worker marker and claim file disagree with the specified owner or generation", to=head)
    if not live(prior.get("expires_at"), now) or prior.get("expires_at") != exact.get("expires_at"):
        guard(WORKER, "Worker lease expiry disagrees with the live operations lease", to=head)
    binding = prior.get("claim_clearance")
    if not binding or binding != exact.get("claim_clearance") or binding.get("proof_path") != req["proof_path"]:
        guard(WORKER, "Original exact-target clearance is missing or inconsistent across ownership records", to=head)
    return prior


def check_lanes(repo, req, checked, observed):
    current = fleet_heads(observed)
    problems = scan_fleet(repo, checked, current, req["target"], req["run_id"], git=git, ensure=ensure)
    if problems:
        raise YieldClaim(problems)
    return current


def make_commits(repo, req, event, heads, snaps, prior, binding, checked, now):
    task, verb = req["target"], req["operation"]
    action = {"op": verb, "track": "lefttosolve", "task": task, "run_id": req["run_id"],
              "generation": req["generation"], "now": now.isoformat()}
    proposed = proposal(snaps, action, prior)
    if not proposed["changed"]:
        status = proposed["status"]
        branch = WORKER if status in ("conflicting_worker_run_file", "worker_busy", "existing_worker_run_file") else OPS
        guard(branch, "Ownership planner declined: " + status, to=heads[branch])
    files = {b: {p: json.loads(v["content"]) for p, v in edits.items()}
             for b, edits in proposed["proposed"].items()}
    ops = files[OPS][PATHS[OPS]]["tasks"]["lefttosolve:" + task]
    claim = files[WORKER][claim_path(req)]
    for record in (ops, claim):
        record["claim_clearance"] = binding
        record["last_request_commit"] = event
    claim["checked_fleet_heads"] = checked
    files[WORKER][PATHS[WORKER]]["new_problem_claim"] = claim
    subject = f"W67 {verb} {task} at generation {proposed['generation']}"
    with tempfile.TemporaryDirectory() as directory:
        commits = {b: commit_files(repo, directory, snaps[b], {p: json_file(v) for p, v in edits.items()}, subject)
                   for b, edits in files.items()}
    return commits, proposed["generation"]


def run(repo, event_head, archive_loader=archive_from_actions, clock=lambda: datetime.now(timezone.utc),
        save_pending=None):
    require(SHA.fullmatch(event_head), "Invalid triggering commit")
    request_raw = git(repo, "show", event_head + ":" + REQUEST).stdout
    req = json.loads(request_raw)
    check_request(req, clock())
    parent = req["worker_parent"]
    first = git(repo, "cat-file", "-p", event_head).stdout.split(b"\n\n", 1)[0].splitlines()
    require([r[7:].decode() for r in first if r.startswith(b"parent ")] == [parent],
            "The versioned request must name its actual worker parent")
    ensure(repo, [parent])
    changed = git(repo, "diff-tree", "--no-commit-id", "--name-only", "-r", "-z", parent, event_head)
    require(REQUEST.encode() in changed.stdout.split(b"\0"), "The triggering commit did not change its request")
    renew = req["operation"] == "heartbeat"
    if renew:
        binding = None
        checked = None
    else:
        exp = req["expected"]
        registry_records(repo, req, {OPS: exp["operations"], LEGACY: exp["legacy"]}, clock(), False)
        checked = exp["fleet_heads"]
        verified = verify_archive(req, *archive_loader(req))
        binding = {"request_commit": event_head, "request_blob": git_blob(request_raw), "request_path": REQUEST,
                   "proof_path": req["proof_path"], "archive": req["archive"], **verified}
        if os.environ.get("GITHUB_ACTOR"):
            binding["push_actor"] = os.environ["GITHUB_ACTOR"]
    attempts = []
    for i in range(3):
        now = clock()
        check_request(req, now)
        heads = advertised(repo)
        ensure(repo, [heads[WORKER]])
        if not git(repo, "ls-tree", heads[WORKER], "--", REQUEST).stdout or (
                oid(repo, "rev-parse", heads[WORKER] + ":" + REQUEST) != git_blob(request_raw)):
            guard(WORKER, "A newer worker request superseded this event", to=heads[WORKER])
        if not ancestor(repo, event_head, heads[WORKER]):
            guard(WORKER, "Cannot confirm this request in the current worker tip's ancestry", to=heads[WORKER])
        snaps, exact = registry_records(repo, req, heads, now, renew)
        snaps[WORKER] = snapshot(repo, WORKER, heads[WORKER])
        if renew:
            prior = worker_owner(repo, req, heads[WORKER], exact, now)
            binding = prior["claim_clearance"]
            if prior.get("last_request_commit") == event_head or exact.get("last_request_commit") == event_head:
                guard(WORKER, "This renewal request has already been consumed", to=heads[WORKER])
            if checked is None:
                checked = prior.get("checked_fleet_heads", {})
                if checked:
                    validate_fleet(checked)
        else:
            prior = read_claim(repo, req, heads[WORKER])
        checked = check_lanes(repo, req, checked, heads)
        commits, generation = make_commits(repo, req, event_head, heads, snaps, prior, binding, checked, now)
        # Recheck independently writable registry/lane changes immediately before
        # the send. Replan when either output's parent has already moved.
        ready = advertised(repo)
        checked = check_lanes(repo, req, checked, ready)
        if ready[LEGACY] != heads[LEGACY] or ready[OPS] != heads[OPS]:
            registry_records(repo, req, ready, clock(), renew)
        moved = [b for b in (OPS, WORKER) if ready[b] != heads[b]]
        if moved:
            attempts.append({"stage": "before_push", "moved_outputs": moved})
            continue
        send_time = clock()
        check_request(req, send_time)
        if renew and utc(prior["expires_at"]) <= send_time:
            guard(OPS, "The owning lease expired before dispatch", to=heads[OPS])
        leases = [f"--force-with-lease=refs/heads/{b}:{heads[b]}" for b in (OPS, WORKER)]
        refspecs = [f"{commits[b]}:refs/heads/{b}" for b in (OPS, WORKER)]
        receipt = {"request": event_head, "request_blob": git_blob(request_raw),
                   "target": req["target"], "operation": req["operation"],
                   "proof_path": req["proof_path"], "run_id": req["run_id"], "generation": generation,
                   "archive": binding["archive"], "upstream_cutoff": binding["upstream_cutoff"],
                   "filing_coverage": binding.get("filing_coverage"),
                   "before": {b: ready[b] for b in PATHS}, "commits": commits, "attempt": i + 1, "earlier": attempts[:]}
        if save_pending:
            save_pending({**receipt, "status": "PUSH_PENDING"})
        denied = False
        try:
            push = git(repo, "push", "--atomic", "--porcelain", *leases, "origin", *refspecs, allow_fail=True)
            receipt["push_exit"] = push.returncode
            # Only an explicit rejection of both branch updates constitutes a
            # retryable negative acknowledgement. A timeout receives readback only.
            rejected = {line.split(b"\t")[1].split(b":")[-1].decode() for line in push.stdout.splitlines()
                        if line.startswith(b"!\t") and line.count(b"\t") == 2}
            denied = bool(push.returncode and rejected == {"refs/heads/" + b for b in commits})
        except subprocess.TimeoutExpired:
            receipt["push_exit"] = "timeout"
        try:
            after = advertised(repo)
            receipt["readback"] = {b: after[b] for b in PATHS}
            moved = [b for b in commits if after[b] != heads[b]]
            if denied and moved:
                attempts.append({"stage":"atomic_rejection", "moved_outputs":moved})
                continue
            retained = {b: ancestor(repo, commits[b], after[b]) for b in commits}
        except (RuntimeError, ValueError, subprocess.TimeoutExpired):
            return {**receipt, "status": "YIELD_UNCONFIRMED", "reason": "Cannot verify the remote commit ancestry"}
        if not all(retained.values()):
            unresolved = [b for b in commits if not retained[b]]
            return {**receipt, "status": "YIELD_REJECTED" if denied else "YIELD_UNCONFIRMED",
                    "findings": [{"ref": b, "reason": "Generated commit was not confirmed at the remote tip"}
                                 for b in unresolved]}
        # Both commits landed. Recheck any later writer against the same owner.
        # The push is never repeated once acceptance has been established.
        try:
            applied = {**req, "generation": generation}
            _, owner = registry_records(repo, applied, after, clock(), True)
            worker_owner(repo, applied, after[WORKER], owner, clock())
            check_lanes(repo, req, checked, after)
        except YieldClaim as problem:
            return {**receipt, "status": "HOLD_AFTER_COMMIT", "findings": problem.findings}
        except (RuntimeError, ValueError, KeyError, subprocess.TimeoutExpired):
            return {**receipt, "status": "YIELD_UNCONFIRMED",
                    "reason": "Both commits landed; exact ownership could not be fully read back"}
        return {**receipt, "status": "APPLIED"}
    changed_refs = sorted({b for a in attempts for b in a["moved_outputs"]})
    raise YieldClaim([{"ref": b, "reason": "Concurrent writes exhausted three bounded CAS planning attempts"}
                      for b in changed_refs])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path, required=True)
    args = parser.parse_args()
    try:
        require(os.environ.get("GITHUB_REPOSITORY") == REPO and
                os.environ.get("GITHUB_REF") == "refs/heads/" + WORKER and
                os.environ.get("GITHUB_EVENT_NAME") == "push", "Unexpected Actions event")
        repo = Path(os.environ["GITHUB_WORKSPACE"])
        allowed = {"https://github.com/" + REPO, "https://github.com/" + REPO + ".git"}
        for flag in ([], ["--push"]):
            urls = git(repo, "remote", "get-url", *flag, "--all", "origin").stdout.decode().splitlines()
            require(len(urls) == 1 and urls[0] in allowed, "Unexpected fetch or push repository")
        receipt = run(repo, os.environ["GITHUB_SHA"],
                      save_pending=lambda entry: args.receipt.write_text(json_file(entry)))
    except YieldClaim as error:
        receipt = {"status": "YIELD", "findings": error.findings}
    except Exception as error:
        # Only known validation errors have bounded, credential-free messages.
        reason = str(error) if isinstance(error, ValueError) else type(error).__name__
        receipt = {"status": "UNCONFIRMED", "reason": reason}
    args.receipt.write_text(json_file(receipt))
    print(json_file(receipt), end="")
    return 0 if receipt["status"] == "APPLIED" else 2


if __name__ == "__main__":
    sys.exit(main())
