#!/usr/bin/env python3
"""Publish and reconcile verified math-work batches with Left to Solve."""

import argparse
import datetime as dt
import fcntl
import hashlib
import json
import os
import plistlib
import re
import secrets
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
from pathlib import Path
from urllib.parse import unquote, urlencode, urlsplit


OWNER = "tharunekam"
MATH_WORK = f"{OWNER}/math-work"
FORK = f"{OWNER}/open-math-agents"
UPSTREAM = "lefttosolve2/open-math-agents"
SITE = "https://lefttosolve.com"
CONTROL = "research/math-fleet/CONTROL.json"
RECOVERY = "verification/oma-recovery-20261203"
READY = "verification/oma-publication/ready.json"
OPERATIONS = "research/agent-operations/CONTROL.json"
VERIFIED_FORK = "verification/oma-publication/verified-fork.json"
BATCH_HOLDS = "verification/oma-publication/batch-holds.json"
DEPENDENCY_RETRIES = "verification/oma-publication/dependency-retries.json"
STATE_REF = "refs/remotes/oma-publisher"
RECHECK = {"partially_landed", "earlier_pr", "upstream_inputs_changed", "upstream_target_changed",
           "overlapping_pr", "worker_handoff_changed", "site_overlap", "dependency_recovery_hold"}
SOURCE_PATH = re.compile(r"(?:proofs|reductions|statements)/[A-Za-z0-9_.'-]{1,200}\.lean")
WORKER = re.compile(r"w(?:0[1-9]|[1-9][0-9]+)")
GIT_SHA = re.compile(r"[0-9a-f]{40}")
DIGEST = re.compile(r"[0-9a-f]{64}")
BATCH_REF = re.compile(r"oma/batch-[A-Za-z0-9-]{1,80}")
LABEL = "com.tharunekam.math-work-publisher"
INTERVAL = 1800
CHECKS_PER_RUN = 6
CATALOG_STATUS_READERS = {"tools/check.sh": "86418813a1ec40ac6f59c89920c7201c5788af1a",
                          "tools/lint.py": "1de1860775096b64aa201a05483e73a5b8309d61"}
SOURCE_DIRECTORIES = ("proofs", "reductions", "statements")
SITE_CONSENT = ("I publish these files under the Apache License 2.0, as when opening a pull request to "
                "lefttosolve2/open-math-agents (consent v1)")


class Unavailable(Exception):
    """An external operation failed or did not establish its result."""


def timestamp():
    return dt.datetime.now(dt.UTC).isoformat()


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, value):
    with tempfile.NamedTemporaryFile("w", dir=path.parent, delete=False) as out:
        json.dump(value, out, indent=2, sort_keys=True)
        out.write("\n")
        temporary = Path(out.name)
    os.replace(temporary, path)


def run(*args, cwd=None, data=None, env=None, timeout=60, required=True):
    try:
        result = subprocess.run(args, cwd=cwd, input=data, env=env, capture_output=True, timeout=timeout)
    except subprocess.TimeoutExpired as exc:
        raise Unavailable(f"{args[0]} timed out") from exc
    if required and result.returncode:
        message = result.stderr.decode("utf-8", "replace")
        status = re.search(r"(?:HTTP\)?\s+|returned error: )(\d{3})", message)
        if status:
            cause = f"HTTP {status[1]}"
        elif "commit_refs_rules" in message:
            cause = "commit_refs_rules"
        else:
            cause = f"exit {result.returncode}"
        raise Unavailable(f"{args[0]} {args[1]} returned {cause}")
    return result


def git(repo, *args, **kwargs):
    return run("git", "-C", str(repo), *args, **kwargs).stdout


def git_text(repo, *args, **kwargs):
    return git(repo, *args, **kwargs).decode().strip()


def gh_json(*args):
    value = json.loads(run("gh", "api", *args, timeout=35).stdout)
    return value


def repo_json(repo, revision, path):
    return json.loads(git(repo, "show", f"{revision}:{path}"))


def checkout_commit(repo, revision):
    return git_text(repo, "rev-parse", f"{revision}^{{commit}}")


def tree(repo, revision, paths=()):
    entries = git(repo, "ls-tree", "-r", "-z", revision, "--", *paths).split(b"\0")
    result = {}
    for entry in filter(None, entries):
        meta, name = entry.split(b"\t", 1)
        mode, kind, oid = meta.split()
        if mode in (b"100644", b"100755") and kind == b"blob":
            result[name.decode()] = oid.decode()
    return result


def git_blob(repo, commit, path):
    return git(repo, "show", f"{commit}:{path}")


def fork_tip(repo, branch):
    lines = git_text(repo, "ls-remote", "--refs", "origin", f"refs/heads/{branch}", timeout=35).splitlines()
    if not lines:
        return None
    fields = lines[0].split()
    if len(lines) != 1 or len(fields) != 2 or fields[1] != f"refs/heads/{branch}" or not GIT_SHA.fullmatch(fields[0]):
        raise Unavailable("fork ref lookup returned an unexpected result")
    return fields[0]


def existing_pr(branch):
    query = """query($branch: String!) {
      repository(owner: "lefttosolve2", name: "open-math-agents") {
        pullRequests(first: 10, baseRefName: "main", headRefName: $branch) {
          totalCount pageInfo { hasNextPage }
          nodes { number url state headRefName headRefOid baseRefName author { login }
                  headRepository { nameWithOwner } baseRepository { nameWithOwner } }
        }
      }
    }"""
    page = publisher_graphql(query, branch=branch)["repository"]["pullRequests"]
    nodes = page["nodes"]
    if page["pageInfo"]["hasNextPage"] is not False or page["totalCount"] != len(nodes):
        raise Unavailable("GitHub returned an incomplete PR lookup")
    result = [row for row in nodes if (row.get("headRepository") or {}).get("nameWithOwner", "").lower() == FORK]
    if any(row.get("headRepository") is None and (row.get("author") or {}).get("login", "").lower() == OWNER
           for row in nodes):
        raise Unavailable("GitHub omitted the fork for an existing PR")
    if len(result) > 1:
        raise Unavailable("upstream returned an ambiguous PR list")
    if not result:
        return None
    pr = result[0]
    if pr["state"] not in {"OPEN", "CLOSED", "MERGED"} or not GIT_SHA.fullmatch(pr["headRefOid"] or ""):
        raise Unavailable("GitHub omitted the state or head of the existing PR")
    return validate_pr({"number": pr["number"], "html_url": pr["url"],
                        "state": "open" if pr["state"] == "OPEN" else "closed", "user": pr["author"],
                        "head": {"ref": pr["headRefName"], "sha": pr["headRefOid"], "repo": {"full_name": FORK}},
                        "base": {"ref": pr["baseRefName"], "repo": {"full_name": pr["baseRepository"]["nameWithOwner"]}}},
                       branch)


def validate_pr(pr, branch):
    if (pr["head"]["ref"] != branch or pr["base"]["ref"] != "main"
            or pr["user"]["login"].lower() != OWNER or pr["head"]["repo"] is None
            or pr["head"]["repo"]["full_name"].lower() != FORK
            or pr["base"]["repo"]["full_name"].lower() != UPSTREAM
            or not re.fullmatch(rf"https://github\.com/{UPSTREAM}/pull/[1-9][0-9]*", pr["html_url"])):
        raise Unavailable("upstream PR does not match the fork, branch, and author")
    return pr


def earlier_paths(paths, include_owner=False):
    occupied = {}
    files = sorted(paths)
    # The site excludes the queried author. Two distinct views include every author.
    excluded_authors = (OWNER, UPSTREAM.split("/", 1)[0]) if include_owner else (OWNER,)
    for cursor in range(0, len(files), 18):
        group = files[cursor:cursor + 18]
        for excluded in excluded_authors:
            response = json.loads(run("curl", "--silent", "--show-error", "--fail", "--max-time", "15", "--get",
                                      f"{SITE}/api/pending", "--data-urlencode", "view=earliest",
                                      "--data-urlencode", f"by={excluded}", "--data-urlencode",
                                      "paths=" + ",".join(group), timeout=18).stdout)
            rows = response.get("earliest")
            if not isinstance(rows, dict):
                raise Unavailable("Left to Solve did not provide an exact-path priority lookup")
            for path, row in rows.items():
                matches = [entry for entry in group if path == entry or path.lower() == Path(entry).stem.lower()]
                if (not matches or not isinstance(row, dict) or type(row.get("pr")) is not int
                        or row["pr"] < 1 or not isinstance(row.get("by"), str) or not row["by"]):
                    raise Unavailable("Left to Solve returned an invalid priority entry")
                if include_owner or row["by"].lower() != OWNER:
                    for entry in matches:
                        occupied[entry] = min(occupied.get(entry, row["pr"]), row["pr"])
    return occupied


def site_request(path, data=None):
    # Use the same public HTTPS client as upstream tools/oma.sh.
    with tempfile.TemporaryDirectory(prefix="oma-site-") as tmp:
        output = Path(tmp) / "response.json"
        args = ["curl", "--silent", "--show-error", "--max-time", "120" if data else "18",
                "--output", str(output), "--write-out", "%{http_code}"]
        if data:
            args.extend(["--header", "Content-Type: application/json", "--data-binary", "@-"])
        result = run(*args, SITE + path, data=data, timeout=125 if data else 23, required=False)
        code = int(result.stdout.decode() or "0")
        try:
            body = json.loads(output.read_bytes())
        except (OSError, ValueError):
            body = {}
        return code, body if isinstance(body, dict) else {}


def site_earliest(paths):
    occupied = set()
    files = sorted(paths)
    for offset in range(0, len(files), 22):
        group = files[offset:offset + 22]
        # A worker can sign using the same GitHub handle outside this journal.
        query = urlencode({"view": "earliest", "paths": ",".join(group)})
        code, response = site_request("/api/queue?" + query)
        rows = response.get("earliest")
        if code != 200 or response.get("live") is not True or not isinstance(rows, dict) or set(rows) - set(group):
            raise Unavailable(f"Left to Solve receipt priority lookup failed (HTTP {code})")
        occupied.update(rows)
    return occupied


def read_site_submission(directory, entry):
    submission = entry["submission"]
    if not re.fullmatch(r"[0-9a-f]{24}", submission) or submission != directory.name:
        raise ValueError("invalid local Left to Solve submission id")
    code, record = site_request(f"/api/submissions/{submission}")
    if code != 200:
        return code, None
    if (record.get("id") != submission or record.get("handle") != OWNER
            or record.get("manifest") != (directory / "manifest").read_text()):
        raise Unavailable("the public site receipt differs from the signed manifest")
    for row in record["receipts"]:
        binding = entry["files"].get(row["path"], {})
        if any(row.get(key) != binding.get(key) for key in ("sha256", "gitBlob")) or not binding:
            raise Unavailable("the site receipt does not match the checked source")
    return code, record


def site_submissions(state_dir, state, dry_run):
    active, historical, origins = set(), set(), set()
    observations = {}
    for path in sorted((state_dir / "site-submissions").glob("*/index.json")):
        entry = json.loads(path.read_bytes())
        submission = entry["submission"]
        receipt_path = path.parent / "receipt.json"
        try:
            code, record = read_site_submission(path.parent, entry)
        except (Unavailable, ValueError, KeyError):
            code, record = 0, None
        if record and not dry_run:
            write_json(receipt_path, record)
        if record is None and receipt_path.is_file():
            record = json.loads(receipt_path.read_bytes())
        if record is None:
            # Only retire an unconfirmed send after a public 404 and after
            # the signed request can no longer arrive within its time limit.
            if code != 404 or time.time() - (path.parent / "manifest").stat().st_mtime < 16 * 60:
                active.update(entry["files"])
                observations[submission] = {"pending_response": len(entry["files"])}
            continue
        if record["state"] != "live":
            continue
        counts = {}
        for row in record["receipts"]:
            disposition = row.get("state", "queued")
            counts[disposition] = counts.get(disposition, 0) + 1
            historical.add((row["path"], row["gitBlob"]))
            origins.add((submission, row["path"], row["gitBlob"]))
            if disposition in {"queued", "claimed", "quarantined"}:
                active.add(row["path"])
        for row in record.get("rejected", []):
            binding = entry["files"].get(row["path"])
            if not binding:
                raise Unavailable("the rejected site entry differs from the signed manifest")
            if row["reason"] in {"already_received", "identical_to_an_earlier_receipt"}:
                origins.add((submission, row["path"], binding["gitBlob"]))
                historical.add((row["path"], entry["files"][row["path"]]["gitBlob"]))
                counts["earlier_receipt"] = counts.get("earlier_receipt", 0) + 1
        observations[submission] = counts
    state["site_submissions"] = observations
    state["site_receipt_origins"] = [
        {"submission": submission, "path": path, "gitBlob": blob}
        for submission, path, blob in sorted(origins)
    ]
    return active, historical


def submit_site_batch(oma, batch, state_dir, key, limits, before_post=None):
    nonce = secrets.token_hex(16)
    submission = sha256(f"{OWNER} {nonce}".encode())[:24]
    directory = state_dir / "site-submissions" / submission
    directory.mkdir(mode=0o700, parents=True)
    manifest = directory / "manifest"
    now = dt.datetime.now(dt.UTC).strftime("%Y-%m-%dT%H:%M:%SZ")
    lines = ["lefttosolve submission v1", f"handle {OWNER}", "agent Codex", "model GPT-6",
             f"time {now}", f"nonce {nonce}", "consent " + SITE_CONSENT]
    files, bindings, total = {}, {}, 0
    for path, blob in sorted(batch["files"].items()):
        raw = git(oma, "cat-file", "blob", blob)
        if not SOURCE_PATH.fullmatch(path) or not 0 < len(raw) <= min(524288, limits["fileBytes"]):
            raise Unavailable(f"invalid Lean file for live submission: {path}")
        digest = sha256(raw)
        files[path] = raw.decode("utf-8")
        bindings[path] = {"gitBlob": blob, "sha256": digest}
        lines.append(f"file {path} {blob} {digest}")
        total += len(raw)
    if len(files) > limits["files"] or total > limits["totalBytes"]:
        raise Unavailable("the archived batch exceeds the live submission limits")
    manifest_bytes = ("\n".join(lines) + "\n").encode()
    if len(manifest_bytes) > limits["manifestBytes"]:
        raise Unavailable("the signed proof manifest exceeds the site's limit")
    manifest.write_bytes(manifest_bytes)
    env = dict(os.environ)
    if "SSH_AUTH_SOCK" not in env:
        socket = run("launchctl", "getenv", "SSH_AUTH_SOCK", required=False).stdout.decode().strip()
        if socket:
            env["SSH_AUTH_SOCK"] = socket
    run("ssh-keygen", "-Y", "sign", "-q", "-f", str(key), "-n", "lefttosolve-submit", str(manifest),
        data=b"", env=env, timeout=20)
    payload = json.dumps({"manifest": manifest.read_text(), "signature": manifest.with_suffix(".sig").read_text(),
                          "files": files}, ensure_ascii=False, separators=(",", ":")).encode()
    if len(payload) > limits["bodyBytes"]:
        raise Unavailable("the signed proof request exceeds the site's request limit")
    entry = {"submission": submission, "label": batch["title"], "files": bindings, "status": "sending"}
    (directory / "payload.json").write_bytes(payload)
    if before_post is not None:
        ready = False
        try:
            ready = before_post()
        finally:
            if not ready:
                # No POST or send journal exists. Discard only this newly signed request.
                shutil.rmtree(directory)
        if not ready:
            return None
    write_json(directory / "index.json", entry)
    batch["site_submission"] = submission
    try:
        status, response = site_request("/api/submit", payload)
        write_json(directory / "response.json", {"http": status, "body": response})
    except (Unavailable, ValueError):
        status = 0
    _, record = read_site_submission(directory, entry)
    if record is None:
        raise Unavailable(f"site submission {submission} awaits confirmation (HTTP {status})")
    write_json(directory / "receipt.json", record)
    entry["status"] = "received"
    write_json(directory / "index.json", entry)
    return record


def batch_diff(repo, base, head):
    changed = git_text(repo, "diff", "--name-status", "--no-renames", f"{base}...{head}").splitlines()
    paths = {}
    for row in changed:
        change, path = row.split("\t", 1)
        if change not in {"A", "M"} or not SOURCE_PATH.fullmatch(path) or (change == "M" and not path.startswith("proofs/")):
            raise Unavailable("batch contains a change outside the Lean submission files")
        paths[path] = change
    entries = tree(repo, head, sorted(paths)) if paths else {}
    if set(entries) != set(paths) or not 0 < len(paths) <= 200:
        raise Unavailable("batch file inventory is incomplete")
    return entries


def load_starter_batches(math_work, oma, main, batches):
    recovery = repo_json(math_work, main, f"{RECOVERY}/manifest.json")
    specs = []
    if recovery["schema_version"] == 1:
        first = recovery["upstream_batch"]
        specs.append((first["fork_branch"], first["head_sha"], first["base_sha"],
                      f"{RECOVERY}/upstream-pr.md", first["proof_count"]))
    elif recovery["schema_version"] == 2 and "upstream_batch" not in recovery:
        retired = recovery["retired_upstream_batch"]
        branch, head = retired["fork_branch"], retired["head_sha"]
        if not BATCH_REF.fullmatch(branch) or not GIT_SHA.fullmatch(head):
            raise Unavailable("invalid retired fork batch")
        cached = batches.get(branch)
        if cached is not None and cached["head"] == head:
            cached["status"] = "retired"
    else:
        raise Unavailable("unsupported recovery manifest")

    second = repo_json(math_work, main, f"{RECOVERY}/followup/manifest.json")["submission"]
    specs.append((second["fork_branch"], second["fork_head"], second["canonical_base"],
                  f"{RECOVERY}/followup/upstream-pr.md", len(second["files"])))
    for branch, head, base, body_path, count in specs:
        if not BATCH_REF.fullmatch(branch) or not all(GIT_SHA.fullmatch(sha) for sha in (base, head)):
            raise Unavailable("invalid archived fork batch")
        files = batch_diff(oma, base, head)
        if len(files) != count:
            raise Unavailable("archived batch count does not match its Git tree")
        body = git_blob(math_work, main, body_path).decode()
        batches.setdefault(branch, {"branch": branch, "head": head, "base": base, "files": files, "status": "ready",
                                    "title": f"[batch] {count} verified Lean files from the recovery archive", "body": body,
                                    "published": True, "next_attempt": 0})


def load_verified_fork(math_work, oma, main, batches, *, shallow=False):
    """Enroll the released worker's entire, already checked fork commit."""
    # Merged main is the operator's opt-in. Suspend a cached release if it is
    # withdrawn or cannot be revalidated on this run.
    for entry in batches.values():
        if entry.get("verified_fork"):
            entry["release_current"] = False
    release_tree = tree(math_work, main, [VERIFIED_FORK])
    if not release_tree:
        return
    release = repo_json(math_work, main, VERIFIED_FORK)
    revision, packet_path = receipt_location(release["packet"])
    branch, head, base = release["branch"], release["head"], release["base"]
    if (not re.fullmatch(r"batch/[A-Za-z0-9-]{1,80}", branch)
            or not all(GIT_SHA.fullmatch(oid) for oid in (head, base))):
        raise ValueError("invalid released fork identity")
    packet = repo_json(math_work, revision, packet_path)
    files = packet["files"]
    if (packet["status"] != "READY_FOR_PUBLISH" or packet["fork"] != FORK or packet["upstream"] != UPSTREAM
            or (packet["fork_branch"], packet["fork_head"], packet["upstream_base"]) != (branch, head, base)
            or not 0 < len(files) == release["file_count"] <= 200):
        raise ValueError("release does not match the immutable worker packet")
    blobs = {path: row["blob"] for path, row in files.items()}
    entry = batches.setdefault(branch, {"branch": branch, "head": head, "base": base, "files": blobs,
                                         "status": "verified_fork_hold", "published": True, "next_attempt": 0})
    if (entry["head"], entry["base"], entry["files"]) != (head, base, blobs):
        raise ValueError("the journal already tracks a different release on this branch")
    # Reserve the entire handoff even on the first pass if a Git object or
    # checker receipt cannot be retrieved. No member enters individual rechecks.
    entry.update(verified_fork=True, release_current=False)
    if not local_commit(oma, head) or not local_commit(oma, base):
        depth = ("--depth=2",) if shallow else ()
        git(oma, "fetch", "--no-tags", "--no-write-fetch-head", *depth, "--filter=blob:none",
            "origin", f"refs/heads/{branch}", timeout=90)
    parents = [line[7:] for line in git_text(oma, "cat-file", "-p", head).split("\n\n", 1)[0].splitlines()
               if line.startswith("parent ")]
    if parents != [base] or batch_diff(oma, base, head) != blobs or tree(oma, base, sorted(files)):
        raise ValueError("released commit differs from the checked file additions")
    receipt = repo_json(math_work, *receipt_location(packet["clean_receipt"]))
    if (receipt["fork_repository"], receipt["fork_branch"], receipt["fork_head"],
            receipt["sole_parent_and_checker_commit"]) != (FORK, branch, head, base):
        raise ValueError("stock checker receipt refers to a different commit")
    checked = {row["raw_verdict"]["file"]: row for row in receipt["files"]}
    if set(checked) != set(files) or len(receipt["files"]) != len(files):
        raise ValueError("stock checker receipt has a different file inventory")
    for path, row in files.items():
        raw = git(oma, "cat-file", "blob", blobs[path])
        result = checked[path]
        verdict = result["raw_verdict"]
        if (len(raw) != row["bytes"] or sha256(raw) != row["sha256"] or row["sha256"] != result["source_sha256"]
                or result["exit_code"] != 0 or verdict["verdict"] != "accepted" or verdict["ok"] is not True
                or verdict["target"] != row["lean_target"] or row["official_lint_and_kernel"] != "accepted"
                or set(result["axioms"]) - {"propext", "Classical.choice", "Quot.sound"}):
            raise ValueError(f"released source differs from the accepted stock verdict for {path}")
    exclusions, parents = packet["exclusion_paths"], packet["prerequisite_blobs"]
    if (not set(files).issubset(exclusions) or set(parents) != set(packet["prerequisites"])
            or not all(SOURCE_PATH.fullmatch(path) for path in [*exclusions, *parents])
            or tree(oma, base, sorted(parents)) != parents):
        raise ValueError("invalid coverage or prerequisite paths in verified fork release")
    if not local_commit(math_work, release["claim_commit"]):
        git(math_work, "fetch", "--no-tags", "--no-write-fetch-head", "origin",
            f"+refs/heads/agent-operations:{STATE_REF}/operations", timeout=65)
    approval = repo_json(math_work, release["claim_commit"], OPERATIONS)["tasks"][release["task"]]
    if approval["phase"] != "ready" or approval["checkpoint"] != {"commit": revision, "path": packet_path}:
        raise ValueError("release does not match the operator's claimed worker packet")
    body = git_blob(math_work, *receipt_location(packet["pr_body_file"])).decode()
    entry.update(release_current=True, title=packet["pr_title"], body=body,
                 exclusions=exclusions, prerequisites=parents, release_blob=release_tree[VERIFIED_FORK],
                 task=release["task"], generation=approval["generation"], operator=approval["run_id"],
                 checkpoint=approval["checkpoint"])


def verified_release_authorized(math_work, entry):
    operations = f"{STATE_REF}/operations"
    git(math_work, "fetch", "--no-tags", "--no-write-fetch-head", "origin",
        f"+refs/heads/main:{STATE_REF}/main", f"+refs/heads/agent-operations:{operations}", timeout=65)
    current = tree(math_work, f"{STATE_REF}/main", [VERIFIED_FORK])
    if current.get(VERIFIED_FORK) != entry["release_blob"]:
        return False
    owner = repo_json(math_work, operations, OPERATIONS)["tasks"].get(entry["task"], {})
    return (owner.get("phase") == "ready" and owner.get("run_id") == entry["operator"]
            and owner.get("generation") == entry["generation"] and owner.get("checkpoint") == entry["checkpoint"]
            and (owner["expires_at"] is None
                 or dt.datetime.fromisoformat(owner["expires_at"]) > dt.datetime.now(dt.UTC)))


def verified_fork_inputs_current(math_work, oma, entry, upstream):
    if not entry["release_current"]:
        return False
    paths = set(entry["exclusions"])
    return (verified_release_authorized(math_work, entry)
            and not upstream.get("checker_changes")
            and upstream_paths_known(upstream, paths.union(entry["prerequisites"]))
            and paths.isdisjoint(upstream["files"])
            and all(upstream["files"].get(path) == oid for path, oid in entry["prerequisites"].items())
            and fork_tip(oma, entry["branch"]) == entry["head"] and not existing_pr(entry["branch"])
            and check_batch_inputs(oma, upstream["head"], entry)
            and not earlier_paths(paths, include_owner=True) and not site_earliest(paths))


def verified_fork_current(math_work, oma, entry, upstream, state, state_dir=None, allow_tree_snapshot=False):
    if not verified_fork_inputs_current(math_work, oma, entry, upstream):
        return False
    paths = set(entry["exclusions"])
    try:
        return paths.isdisjoint(competing_batch_paths(state))
    except Unavailable:
        if state_dir is None:
            raise
    try:
        competing = verified_git_batch_paths(oma, upstream["head"], state_dir, state)
    except (KeyError, TypeError, IndexError, AttributeError, ValueError) as error:
        raise Unavailable("invalid native batch priority evidence") from error
    # A first native fetch can take minutes. Recheck custody, fork, upstream inputs,
    # and the signed/PR priority indices before allowing the already-checked batch.
    if not paths.isdisjoint(competing):
        return False
    fresh = fetch_upstream(oma, allow_tree_snapshot)
    return (fresh.get("canonical", fresh["head"]) == upstream.get("canonical", upstream["head"])
            and verified_fork_inputs_current(math_work, oma, entry, fresh))


def record_status(batch, upstream_files, pr):
    landed = sum(upstream_files.get(path) == oid for path, oid in batch["files"].items())
    batch.update(landed=landed, checked_at=timestamp())
    if pr:
        batch["pr"] = pr["html_url"]
        if pr["head"]["sha"] != batch["head"]:
            batch["status"] = "pr_head_changed"
            return False
        batch["status"] = "open" if pr["state"] == "open" else "closed"
        if landed == len(batch["files"]):
            batch["status"] = "landed"
        return False
    if landed == len(batch["files"]):
        batch["status"] = "landed"
        return False
    if landed:
        if batch["status"] not in RECHECK:
            batch["status"] = "partially_landed"
        return False
    return True


def receipt_location(url):
    parsed = urlsplit(url)
    if parsed.scheme != "https" or parsed.netloc != "github.com":
        raise ValueError("official receipt must have an immutable math-work URL")
    match = re.fullmatch(r"/tharunekam/math-work/blob/([a-f0-9]{40})/(.+)", parsed.path)
    if not match:
        raise ValueError("official receipt must have an immutable math-work URL")
    path = unquote(match[2])
    if Path(path).is_absolute() or ".." in Path(path).parts:
        raise ValueError("invalid receipt path")
    return match[1], path


def accepted_receipt(raw, path):
    receipt = json.loads(raw)
    if receipt.get("file") != path or receipt.get("verdict") != "accepted":
        raise ValueError("official checker receipt does not accept the exact target")
    return receipt


def checked_prerequisite(verdict):
    path = verdict.get("prerequisite")
    if isinstance(path, str) and path.startswith(("reductions/", "statements/")) and SOURCE_PATH.fullmatch(path):
        return {"prerequisite_path": path}
    return {}


def target_reserved(entry):
    intent = entry.get("publish_intent") or {}
    lease = entry.get("lease") or {}
    return intent.get("state") == "authorized" or (
        lease.get("expires_at") is not None
        and dt.datetime.fromisoformat(lease["expires_at"]) > dt.datetime.now(dt.UTC)
    )


def opted_in(math_work, worker, folder, path, digest):
    head = f"{STATE_REF}/workers/{worker}"
    handoff = f"{folder}/publisher-ready.json"
    if not tree(math_work, head, [handoff]):
        return False
    marker = repo_json(math_work, head, handoff)
    return marker.get("path") == path and marker.get("sha256") == digest


def checked_worker_candidates(math_work, control):
    """Read durable official-check handoffs after the worker releases its lease."""
    for target, entry in sorted(control["targets"].items()):
        record = entry.get("record") or {}
        worker = record.get("owner", "")
        if record.get("stage") != "official_checked" or not isinstance(worker, str) or not WORKER.fullmatch(worker):
            continue
        if target_reserved(entry):
            continue
        evidence = record["evidence"]
        artifact = evidence["artifact"]
        official = evidence["official_local"]
        review = evidence["independent_review"]
        path, digest = artifact["path"], artifact["proof_sha256"]
        if path != f"proofs/{target}.lean" or not SOURCE_PATH.fullmatch(path) or not DIGEST.fullmatch(digest):
            continue
        if (official.get("verdict") != "accepted" or official.get("proof_sha256") != digest
                or official.get("head_sha") != artifact.get("head_sha") or review.get("verdict") != "pass"
                or review.get("proof_sha256") != digest
                or not review.get("reviewer_id") or review["reviewer_id"] == worker):
            continue
        worker_root = f"research/math-fleet/workers/{worker}/runs"
        try:
            revision, receipt_path = receipt_location(official.get("verdict_ref") or official["report_ref"])
            if not receipt_path.startswith(worker_root + "/"):
                continue
            verdict = accepted_receipt(git_blob(math_work, revision, receipt_path), path)
            run_folder = Path(receipt_path).relative_to(worker_root)
            if len(run_folder.parts) < 2:
                continue
            folder = f"{worker_root}/{run_folder.parts[0]}"
            if not opted_in(math_work, worker, folder, path, digest):
                continue
            choices = tree(math_work, revision, [folder])
            for local_path, oid in choices.items():
                if not local_path.endswith(".lean"):
                    continue
                raw = git(math_work, "cat-file", "blob", oid)
                if sha256(raw) == digest:
                    yield {"path": path, "source": raw, "digest": digest, "worker": worker,
                           "folder": folder, "receipt_commit": revision,
                           **checked_prerequisite(verdict)}
                    break
        except (Unavailable, ValueError, KeyError):
            # Older reports may live on the former fork. Their bytes need an
            # explicit archived handoff before the scheduler can publish them.
            continue


def archived_ready(math_work, main):
    if not tree(math_work, main, [READY]):
        return
    manifest = repo_json(math_work, main, READY)
    paths = {entry["path"] for entry in manifest["files"]}
    paired = {}
    for field, limit in (("paired_submissions", 2), ("submission_groups", CHECKS_PER_RUN)):
        for group in manifest.get(field, []):
            if (not isinstance(group, list) or not 2 <= len(group) <= limit
                    or not all(isinstance(path, str) for path in group)):
                raise ValueError(f"invalid {field} in the proof archive")
            members = set(group)
            if len(members) != len(group) or not members <= paths or members.intersection(paired):
                raise ValueError(f"invalid {field} in the proof archive")
            for path in group:
                paired[path] = group
    for entry in manifest["files"]:
        path = entry["path"]
        row = archive_candidate(math_work, main, str(Path(READY).parent), path, entry["source"],
                                entry["sha256"], entry["receipt"], entry["receipt_sha256"])
        if path in paired:
            row["paired_paths"] = paired[path]
        yield row


def archive_candidate(math_work, main, directory, path, source, digest, receipt_path, receipt_digest):
    for name in (source, receipt_path):
        if not name.startswith(directory + "/") or ".." in Path(name).parts:
            raise ValueError(f"archived submission data must stay under {directory}")
    if not SOURCE_PATH.fullmatch(path) or not DIGEST.fullmatch(digest):
        raise ValueError("invalid archived submission")
    raw = git_blob(math_work, main, source)
    receipt = git_blob(math_work, main, receipt_path)
    if sha256(raw) != digest or sha256(receipt) != receipt_digest:
        raise ValueError("archive proof or receipt changed")
    verdict = accepted_receipt(receipt, path)
    return {"path": path, "source": raw, "digest": digest, "worker": None, "receipt_commit": main,
            **checked_prerequisite(verdict)}


def retired_ready(math_work, main):
    recovery = repo_json(math_work, main, f"{RECOVERY}/manifest.json")
    if recovery["schema_version"] != 2:
        return
    # Retiring a branch prevents replaying its combined PR. Its checked files
    # remain independent candidates, even when this machine has no old journal.
    for entry in recovery["files"]:
        path = entry["path"]
        yield archive_candidate(math_work, main, RECOVERY, path, f"{RECOVERY}/{path}", entry["sha256"],
                                f"{RECOVERY}/{entry['rerun_receipt']}", entry["rerun_receipt_sha256"])


def make_checker(oma, canonical, folder):
    paths = ["tools", "data", "reductions", "statements"]
    if git_text(oma, "ls-tree", canonical, "--", "content/proposals"):
        paths.append("content/proposals")
    # Write a tar file once when there is eligible new work. Background checks
    # never switch a working tree or execute code from a worker branch.
    archive = folder / "canonical.tar"
    run("git", "-C", str(oma), "archive", "--format=tar", f"--output={archive}", canonical, *paths, timeout=240)
    project = folder / "checker"
    project.mkdir()
    with tarfile.open(archive) as data:
        data.extractall(project, filter="data")
    archive.unlink()
    return project


def waiting_for_prerequisite(row, upstream_files, staged):
    prerequisite = row.get("prerequisite_path")
    return bool(prerequisite and prerequisite not in upstream_files and prerequisite not in staged)


def retry_cooling_down(cached, row, state_dir):
    if cached.get("status") not in {"rejected", "fault"} or cached.get("next_attempt", 0) <= time.time():
        return False
    prerequisite = row.get("prerequisite_path")
    if prerequisite and cached["status"] == "rejected":
        try:
            verdict = json.loads((state_dir / "receipts" / f"{row['digest']}.json").read_bytes())
        except (OSError, ValueError):
            return True
        if (isinstance(verdict, dict) and verdict.get("file") == row["path"] and verdict.get("verdict") == "rejected"
                and verdict.get("missingPrerequisite") == prerequisite):
            # The prerequisite is checked again below, including for legacy cached verdicts.
            return False
    return True


def check_inputs(requested, upstream_files, *, limit=CHECKS_PER_RUN):
    available = {row["path"]: row for row in requested}
    selected = {}
    for path, row in available.items():
        if path in selected:
            continue
        group = row.get("paired_paths", [path])
        needed = [member for member in group if member == path or member not in upstream_files]
        if any(member not in available for member in needed) or len(selected.keys() | set(needed)) > limit:
            continue
        staged = set(selected)
        for member in needed:
            if waiting_for_prerequisite(available[member], upstream_files, staged):
                break
            staged.add(member)
        else:
            selected.update((member, available[member]) for member in needed)
    return selected.values()


def fresh_checks(oma, upstream, state_dir, formal, requested, receipts):
    requested = check_inputs(requested, upstream["files"])
    if not requested:
        return {}
    accepted = {}
    with tempfile.TemporaryDirectory(dir=state_dir, prefix="check-") as tmp:
        scratch = Path(tmp)
        checker = make_checker(oma, upstream["head"], scratch)
        for candidate in requested:
            if waiting_for_prerequisite(candidate, upstream["files"], accepted):
                continue
            path, raw, digest = candidate["path"], candidate["source"], candidate["digest"]
            src = checker / path
            src.parent.mkdir(parents=True, exist_ok=True)
            if path in upstream["files"]:
                old = scratch / "incumbent.lean"
                old.write_bytes(git_blob(oma, upstream["head"], path))
                src.write_bytes(raw)
                if not path.startswith("proofs/") or not run(sys.executable, "-I", "tools/prooflen.py", str(old), str(src),
                                                            cwd=checker).stdout.startswith(b"shorter "):
                    receipts[digest] = {"path": path, "status": "upstream_incumbent", "base": upstream["head"],
                                        "incumbent": upstream["files"][path]}
                    src.write_bytes(old.read_bytes())
                    continue
            else:
                src.write_bytes(raw)
            verdict_path = scratch / "verdict.json"
            verdict_path.unlink(missing_ok=True)
            environment = dict(os.environ)
            for key in tuple(environment):
                if key.startswith(("GH_", "GITHUB_", "OMA_")):
                    del environment[key]
            environment["OMA_FC"] = str(formal)
            with (formal / "runtime.lock").open("a") as runtime_lock:
                try:
                    fcntl.flock(runtime_lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                except BlockingIOError as exc:
                    raise Unavailable("the Lean runtime is busy") from exc
                result = run("bash", "tools/check.sh", path, str(verdict_path), cwd=checker,
                             env=environment, timeout=3100, required=False)
            if not verdict_path.is_file():
                raise Unavailable("the official checker did not produce a verdict")
            verdict = json.loads(verdict_path.read_bytes())
            status = verdict["verdict"]
            if result.returncode == 0:
                accepted_receipt(verdict_path.read_bytes(), path)
                if sha256(src.read_bytes()) != digest:
                    raise Unavailable("the source changed during the official check")
                accepted[path] = candidate
            receipts[digest] = {"path": path, "status": status, "base": upstream["head"],
                                "reason": verdict.get("reason"),
                                "next_attempt": int(time.time()) + (7200 if status == "rejected" else INTERVAL)}
            (state_dir / "receipts").mkdir(exist_ok=True)
            write_json(state_dir / "receipts" / f"{digest}.json", verdict)
            if status != "accepted":
                if path in upstream["files"]:
                    src.write_bytes(git_blob(oma, upstream["head"], path))
                else:
                    src.unlink()
    return {row["path"]: row for row in check_inputs(accepted.values(), upstream["files"])}


def prepare_batch(oma, base, accepted, state_dir):
    keys = {path: row["digest"] for path, row in accepted.items()}
    key = sha256(json.dumps([base, keys], sort_keys=True).encode())
    branch = f"oma/batch-fleet-{key[:24]}"
    with tempfile.TemporaryDirectory(dir=state_dir, prefix="index-") as tmp:
        env = dict(os.environ, GIT_INDEX_FILE=str(Path(tmp) / "index"))
        git(oma, "read-tree", base, env=env)
        files = {}
        for path, row in sorted(accepted.items()):
            blob = git_text(oma, "hash-object", "-w", "--stdin", data=row["source"])
            git(oma, "update-index", "--add", "--cacheinfo", f"100644,{blob},{path}", env=env)
            files[path] = blob
        # Every new blob was written above. A partial clone may omit blobs
        # inherited unchanged from the exact canonical base.
        tree_sha = git_text(oma, "write-tree", "--missing-ok", env=env)
        title = f"[batch] {len(files)} verified math-work Lean files"
        head = git_text(oma, "commit-tree", tree_sha, "-p", base, "-m", title)
    if batch_diff(oma, base, head) != files:
        raise Unavailable("prepared branch differs from the checked files")
    git(oma, "update-ref", f"refs/oma-publisher/{branch}", head)
    body = "Agent: Codex\n\nThese files passed the official local checker.\n\n"
    body += "| File | Problem | Lease |\n|---|---|---|\n"
    body += "\n".join(f"| `{path}` | {SITE}/p/{Path(path).stem} | none |" for path in files) + "\n"
    return {"branch": branch, "base": base, "head": head, "files": files, "title": title,
            "body": body, "published": False, "status": "ready", "next_attempt": 0,
            "worker_sources": {path: {"worker": row["worker"], "digest": row["digest"], "folder": row["folder"]}
                               for path, row in accepted.items() if row["worker"]}}


def catalog_with_checked_statuses(oma, revision, checked_ids):
    catalog = repo_json(oma, revision, "data/catalog.json")
    if not isinstance(catalog, dict) or not isinstance(catalog.get("problems"), list):
        raise ValueError("invalid upstream problem catalog")
    for row in catalog["problems"]:
        if not isinstance(row, dict) or not isinstance(row.get("id"), str):
            raise ValueError("invalid upstream catalog row")
        status = row.get("erdosState")
        if row["id"] not in checked_ids and isinstance(status, str) and status in {
                "open (Lean)", "proved (Lean)", "disproved (Lean)", "solved (Lean)"}:
            row["erdosState"] = status.removesuffix(" (Lean)")
    return json.dumps(catalog, sort_keys=True, separators=(",", ":"))


def check_batch_inputs(oma, upstream, batch):
    # Preserve the checked definitions and tool inputs while retrying a batch.
    proof_inputs = {"tools/check.sh", "tools/lint.py", "tools/oma_stage.lean",
                    "tools/oma_audit.lean", "tools/step-disproofs-enabled", "data/catalog.json"}
    for path in batch["files"]:
        target = path.split("/", 1)[1][:-5]
        pieces = target.split(".")
        proof_inputs.update(f"reductions/{'.'.join(pieces[:i])}.lean"
                            for i in range(2, len(pieces) + 1) if re.fullmatch(r"R[0-9]+", pieces[i - 1]))
        root = re.split(r"\.R[0-9]+(?=\.|$)", target, maxsplit=1)[0]
        proof_inputs.add(f"statements/{root}.lean")
    changed = git_text(oma, "diff", "--name-only", batch["base"], upstream, "--", *sorted(proof_inputs))
    if changed != "data/catalog.json" or not batch.get("verified_fork"):
        return not changed
    # These stock readers use the formal-conjectures pin and classify the target
    # by the leading status word. Keep the original full-blob check for other versions.
    if tree(oma, upstream, sorted(CATALOG_STATUS_READERS)) != CATALOG_STATUS_READERS:
        return False
    checked_ids = set()
    for path in batch["files"]:
        parts = Path(path).stem.split(".")
        checked_ids.update(".".join(parts[:end]) for end in range(1, len(parts) + 1))
    return (catalog_with_checked_statuses(oma, batch["base"], checked_ids)
            == catalog_with_checked_statuses(oma, upstream, checked_ids))


def create_pr(batch):
    data = json.dumps({"title": batch["title"], "body": batch["body"], "base": "main",
                       "head": f"{OWNER}:{batch['branch']}"}).encode()
    pr = json.loads(run("gh", "api", "--method", "POST", f"repos/{UPSTREAM}/pulls",
                        "--input", "-", data=data, timeout=35).stdout)
    return validate_pr(pr, batch["branch"])


def failure(batch, error):
    failures = batch.get("failures", 0) + 1
    batch.update(status="retry", failures=failures, error=str(error),
                 next_attempt=int(time.time()) + min(4 * 3600, INTERVAL * (2 ** min(failures - 1, 3))))


def worker_batch_authorized(math_work, entry):
    sources = entry.get("worker_sources", {})
    git(math_work, "fetch", "--no-tags", "--no-write-fetch-head", "origin",
        f"+refs/heads/math-fleet-control:{STATE_REF}/control", timeout=45)
    control = repo_json(math_work, f"{STATE_REF}/control", CONTROL)
    locations = {f"+refs/heads/research/math-fleet/{item['worker']}:{STATE_REF}/workers/{item['worker']}"
                 for item in sources.values()}
    if locations:
        git(math_work, "fetch", "--no-tags", "--no-write-fetch-head", "origin", *sorted(locations), timeout=45)
    for path in entry["files"]:
        target = control["targets"].get(Path(path).stem, {})
        if target_reserved(target):
            return False
        source = sources.get(path)
        if source is None:
            continue
        record = target.get("record") or {}
        artifact = (record.get("evidence") or {}).get("artifact") or {}
        if (record.get("stage") != "official_checked" or record.get("owner") != source["worker"]
                or artifact.get("proof_sha256") != source["digest"]
                or not opted_in(math_work, source["worker"], source["folder"], path, source["digest"])):
            return False
    return True


def upstream_paths_known(upstream, paths):
    unavailable = upstream.get("unavailable_directories", {})
    return all(path.split("/", 1)[0] not in unavailable for path in paths)


def consider_batch(math_work, oma, upstream, entry, state_file, state, allow_submit, open_paths=(),
                   priority_paths=None, site=None):
    if not upstream_paths_known(upstream, entry["files"]):
        return False
    branch, head = entry["branch"], entry["head"]
    pr = existing_pr(branch)
    if not record_status(entry, upstream["files"], pr):
        return False
    if entry["status"] in RECHECK and not entry.get("verified_fork"):
        return False
    if not allow_submit or entry["next_attempt"] > time.time():
        return False
    pinned = entry.get("verified_fork")
    state_dir = Path(state_file).parent if pinned and state_file is not None else None
    if pinned and not verified_fork_current(math_work, oma, entry, upstream, state, state_dir, site is not None):
        entry["status"] = "verified_fork_hold"
        return False
    if open_paths and set(entry.get("exclusions", entry["files"])).intersection(open_paths):
        entry["status"] = "overlapping_pr"
        return False
    if site is None:
        tip = fork_tip(oma, branch)
        if tip is not None and tip != head:
            entry["status"] = "fork_head_changed"
            return False
        if tip is None and entry["published"]:
            entry["status"] = "fork_head_missing"
            return False
    if not check_batch_inputs(oma, upstream["head"], entry):
        entry["status"] = "upstream_inputs_changed"
        return False
    # A different proof occupying a file added by this branch needs a new
    # comparison and check. Existing shorter replacements use their base.
    before = tree(oma, entry["base"], sorted(entry["files"]))
    if any(upstream["files"].get(path) != before.get(path) for path in entry["files"]):
        entry["status"] = "upstream_target_changed"
        return False
    competitors = earlier_paths(entry["files"])
    if competitors:
        entry.update(status="earlier_pr", earlier=competitors)
        return False
    if not worker_batch_authorized(math_work, entry):
        entry["status"] = "worker_handoff_changed"
        return False
    if site is not None:
        if site_earliest(entry["files"]):
            entry["status"] = "site_overlap"
            return False
        try:
            before_post = site.get("before_post")
            if pinned:
                def before_post():
                    return verified_fork_current(math_work, oma, entry, fetch_upstream(oma, True), state, state_dir, True)
            record = submit_site_batch(oma, entry, site["directory"], site["key"], site["limits"],
                                       before_post=before_post)
        except (Unavailable, ValueError, KeyError) as error:
            failure(entry, error)
            return True
        if record is None:
            entry["status"] = "verified_fork_hold" if pinned else "dependency_recovery_hold"
            return False
        if record["state"] != "live":
            failure(entry, Unavailable("Left to Solve switched away from live submission"))
            return True
        entry["status"] = "site_tracked"
        entry.pop("error", None)
        return True
    # A worker check or provider retry may have taken minutes. Refresh all
    # authors' open batches before publishing the ref, and again after a push.
    priority_paths = priority_paths or competing_batch_paths
    if set(entry["files"]).intersection(priority_paths(state)):
        entry["status"] = "overlapping_pr"
        return False
    if tip is None:
        result = run("git", "-C", str(oma), "push", "origin", f"{head}:refs/heads/{branch}",
                     timeout=65, required=False)
        if fork_tip(oma, branch) != head:
            message = result.stderr.decode("utf-8", "replace")
            reason = "commit_refs_rules" if "commit_refs_rules" in message else f"exit {result.returncode}"
            raise Unavailable(f"fork push did not publish the checked head ({reason})")
        entry["published"] = True
        if not worker_batch_authorized(math_work, entry):
            entry["status"] = "worker_handoff_changed"
            return False
        pr = existing_pr(branch)
        if pr:
            record_status(entry, upstream["files"], pr)
            return False
        if set(entry["files"]).intersection(priority_paths(state)):
            entry["status"] = "overlapping_pr"
            return False
    if pinned and not verified_fork_current(math_work, oma, entry, fetch_upstream(oma), state, state_dir):
        entry["status"] = "verified_fork_hold"
        return False
    entry.update(status="checking_pr_response", next_attempt=int(time.time()) + INTERVAL)
    write_json(state_file, state)
    try:
        pr = create_pr(entry)
    except (Unavailable, ValueError, KeyError) as error:
        failure(entry, error)
        try:
            pr = existing_pr(branch)
        except Unavailable:
            return True
        if not pr:
            return True
    record_status(entry, upstream["files"], pr)
    entry.pop("error", None)
    entry.pop("earlier", None)
    return True


def recheck_candidates(oma, batches):
    for batch in batches:
        if batch.get("verified_fork") or batch["status"] not in RECHECK:
            continue
        for path, oid in batch["files"].items():
            raw = git(oma, "cat-file", "blob", oid)
            source = batch.get("worker_sources", {}).get(path, {})
            if not source:
                yield {"path": path, "source": raw, "digest": sha256(raw), "worker": None}


# The site's earliest-path service covers single-file filings. Upstream's
# batch_pr.sh also consults the paths changed by all authors' open [batch] PRs, including a different batch from this account.
BATCH_FIELDS = """
    id number title state createdAt updatedAt baseRefName baseRefOid headRefOid changedFiles
    repository { nameWithOwner } author { login }
"""
BATCH_SEARCH = """
    query($filter: String!, $cursor: String) {
      search(query: $filter, type: ISSUE, first: 100, after: $cursor) {
        issueCount pageInfo { endCursor hasNextPage }
        nodes { ... on PullRequest { %s } }
      }
    }
""" % BATCH_FIELDS


def publisher_graphql(query, **variables):
    params = [arg for name, value in variables.items() if value is not None
              for arg in ("-f", f"{name}={value}")]
    response = gh_json("graphql", "-f", f"query={query}", *params)
    if response.get("errors") or not isinstance(response.get("data"), dict):
        raise Unavailable("GitHub did not complete the open-batch lookup")
    return response["data"]


def open_competing_batches(updated_since=None):
    # Search caps each filter at 1,000 results. Split dense creation-time
    # windows before paginating; both halves are inclusive and disjoint.
    def date(seconds):
        return dt.datetime.fromtimestamp(seconds, dt.UTC).strftime("%Y-%m-%dT%H:%M:%SZ")

    windows = [(0, int(time.time()))]
    batches, seen = {}, set()
    initial_count = None
    search = BATCH_SEARCH
    if updated_since:
        # Changed-file counts require a Git diff on the API server. The local
        # Git index only needs identities for recently changed PRs.
        search = search.replace(" changedFiles", "")
    while windows:
        start, end = windows.pop()
        query = (f'repo:{UPSTREAM} is:pr is:open base:main in:title "[batch]" '
                 f'created:{date(start)}..{date(end)} sort:created-asc')
        if updated_since:
            query += f" updated:>={updated_since}"
        page = publisher_graphql(search, filter=query)["search"]
        count = page["issueCount"]
        if type(count) is not int or count < 0 or not isinstance(page.get("nodes"), list):
            raise Unavailable("invalid GitHub open-batch search response")
        if initial_count is None:
            initial_count = count
        if count > 1000:
            if not page["nodes"]:
                raise Unavailable("GitHub omitted the oldest open batch in a crowded window")
            first = int(dt.datetime.fromisoformat(page["nodes"][0]["createdAt"]).timestamp())
            split = (max(start, first) + end) // 2
            if split >= end:
                raise Unavailable("GitHub search cannot cover this one-second batch window")
            windows.extend([(split + 1, end), (start, split)])
            continue
        numbers, cursors = set(), set()
        while True:
            if page["issueCount"] != count or not isinstance(page["nodes"], list):
                raise Unavailable("the open-batch inventory changed during pagination")
            if type(page["pageInfo"]["hasNextPage"]) is not bool:
                raise Unavailable("GitHub omitted open-batch pagination metadata")
            for pr in page["nodes"]:
                if (not pr or pr["state"] != "OPEN" or pr["baseRefName"] != "main"
                        or pr["repository"]["nameWithOwner"].lower() != UPSTREAM):
                    raise Unavailable("GitHub returned an unexpected open-batch listing")
                number = pr["number"]
                if number in seen:
                    raise Unavailable("duplicate PR in the open-batch inventory")
                seen.add(number)
                numbers.add(number)
                if re.match(r"^\s*\[batch\]", pr["title"], re.I):
                    batches[number] = pr
            if not page["pageInfo"]["hasNextPage"]:
                break
            cursor = page["pageInfo"]["endCursor"]
            if not cursor or cursor in cursors or len(numbers) >= count:
                raise Unavailable("GitHub returned incomplete open-batch pagination")
            cursors.add(cursor)
            page = publisher_graphql(search, filter=query, cursor=cursor)["search"]
        if len(numbers) != count:
            raise Unavailable("GitHub returned an incomplete open-batch inventory")
    if len(seen) != initial_count:
        raise Unavailable("open-batch count changed between creation-time windows")
    return batches


def batch_identity(pr):
    # This is the base OID on the PR. Reading the live main ref here would
    # invalidate thousands of still-identical PR inventories on every merge.
    if (not GIT_SHA.fullmatch(pr.get("baseRefOid") or "") or not GIT_SHA.fullmatch(pr.get("headRefOid") or "")
            or not pr.get("updatedAt") or type(pr.get("changedFiles")) is not int or pr["changedFiles"] < 0):
        raise Unavailable("GitHub omitted the revision or changed-file count of a batch")
    return [pr["baseRefOid"], pr["headRefOid"], pr["updatedAt"], pr["changedFiles"]]


def same_open_batch(expected, actual):
    if (not actual or actual["id"] != expected["id"] or actual["number"] != expected["number"]
            or actual["state"] != "OPEN" or actual["baseRefName"] != "main"
            or actual["repository"]["nameWithOwner"].lower() != UPSTREAM
            or batch_identity(actual) != batch_identity(expected)):
        raise Unavailable("the open batch changed while its files were being read")


def rest_batch_files(pr):
    # REST includes the old path for renames. For large file lists, require
    # every page and verify the PR revision again after the final page.
    if pr["changedFiles"] > 3000:
        raise Unavailable("open batch exceeds the GitHub file-list limit")
    pages = gh_json("--paginate", "--slurp", "--method", "GET",
                    f"repos/{UPSTREAM}/pulls/{pr['number']}/files", "-F", "per_page=100")
    if not isinstance(pages, list) or any(not isinstance(page, list) for page in pages):
        raise Unavailable("invalid open-batch file pagination")
    files = [row for page in pages for row in page]
    paths = {row["filename"] for row in files}
    if len(paths) != len(files) or len(files) != pr["changedFiles"]:
        raise Unavailable("incomplete open-batch file list")
    for row in files:
        if row["status"] == "renamed":
            if not row.get("previous_filename"):
                raise Unavailable("GitHub omitted the previous filename of a rename")
            paths.add(row["previous_filename"])
    query = "query($id: ID!) { node(id: $id) { ... on PullRequest { %s } } }" % BATCH_FIELDS
    same_open_batch(pr, publisher_graphql(query, id=pr["id"])["node"])
    return paths


def graphql_pr_paths(pr, files):
    if (files["totalCount"] != pr["changedFiles"] or not isinstance(files["nodes"], list)
            or type(files["pageInfo"]["hasNextPage"]) is not bool):
        raise Unavailable("inconsistent open PR changed-file count")
    if files["pageInfo"]["hasNextPage"] or any(row["changeType"] == "RENAMED" for row in files["nodes"]):
        return rest_batch_files(pr)
    paths = {row["path"] for row in files["nodes"]}
    if len(paths) != pr["changedFiles"] or len(files["nodes"]) != len(paths):
        raise Unavailable("GitHub returned an incomplete open PR file list")
    return paths


def competing_batch_paths(state):
    try:
        return collect_competing_batch_paths(state)
    except (KeyError, AttributeError, IndexError, TypeError) as error:
        raise Unavailable("GitHub returned malformed open-batch data") from error


def collect_competing_batch_paths(state):
    batches = open_competing_batches()
    cache = state.setdefault("competing_batch_files", {})
    missing = [pr for number, pr in batches.items()
               if cache.get(str(number), {}).get("identity") != batch_identity(pr)]
    # Fetch the common case in groups. Each response binds its file list and
    # revision in the same PR object, avoiding one REST request per open batch.
    for offset in range(0, len(missing), 20):
        group = missing[offset:offset + 20]
        nodes = " ".join(f"p{i}: node(id:{json.dumps(pr['id'])}) {{ ... on PullRequest {{ {BATCH_FIELDS}"
                         " files(first:100) { totalCount pageInfo { hasNextPage } nodes { path changeType } } } }"
                         for i, pr in enumerate(group))
        result = publisher_graphql("query { " + nodes + " }")
        for i, pr in enumerate(group):
            row = result[f"p{i}"]
            same_open_batch(pr, row)
            paths = graphql_pr_paths(pr, row["files"])
            cache[str(pr["number"])] = {
                "identity": batch_identity(pr), "paths": sorted(path for path in paths if SOURCE_PATH.fullmatch(path)),
            }
    return {path for number in batches for path in cache[str(number)]["paths"]}


def verified_batch_revisions(oma, canonical, state_dir, since=None):
    """Return a complete open batch roster with immutable Git trees' commit IDs."""
    try:
        # changedFiles can make the GraphQL search itself fail before returning a single PR.
        rows = open_competing_batches(updated_since=since or "1970-01-01T00:00:00Z")
        revisions = {n: (r["baseRefOid"], r["headRefOid"]) for n, r in rows.items()}
    except (Unavailable, KeyError, TypeError, ValueError):
        # The upstream helper's windowed REST search detects gaps, including reopened
        # batches. Join its complete list to REST pull metadata, which includes both OIDs.
        with tempfile.TemporaryDirectory(dir=state_dir, prefix="verified-batch-roster-") as tmp:
            folder = Path(tmp)
            library, queue = folder / "batch_lib.sh", folder / "queue.tsv"
            library.write_bytes(git_blob(oma, canonical, "tools/batch_lib.sh"))
            env = dict(os.environ)
            coreutils = Path("/opt/homebrew/opt/coreutils/libexec/gnubin")
            if coreutils.is_dir():
                env["PATH"] = str(coreutils) + os.pathsep + env["PATH"]
            run("bash", "-uo", "pipefail", "-c", 'source "$1" && REPO=$2 && list_open_batches "$3"',
                "verified-batch-roster", str(library), UPSTREAM, str(queue), env=env, timeout=1000)
            expected = {int(row.split()[0]) for row in queue.read_text().splitlines()}
        fields = ('.[] | select(.title | test("^\\\\s*\\\\[batch\\\\]"; "i")) | '
                  '[.number, .base.sha, .head.sha] | @tsv')
        result = run("gh", "api", "--paginate", "--method", "GET", f"repos/{UPSTREAM}/pulls",
                     "-f", "state=open", "-f", "base=main", "-f", "sort=created", "-f", "direction=asc",
                     "-F", "per_page=100", "--jq", fields, timeout=1600)
        revisions = {}
        for line in result.stdout.decode().splitlines():
            number, base, head = line.split("\t")
            n = int(number)
            if n in revisions:
                raise Unavailable("duplicate PR in the REST batch revision inventory")
            revisions[n] = (base, head)
        # A live listing can gain PRs while it is paginated. Keep all additions and
        # resolve each missing number individually before treating the roster as complete.
        for number in expected - revisions.keys():
            pr = gh_json(f"repos/{UPSTREAM}/pulls/{number}")
            if pr.get("number") != number or pr.get("state") not in {"open", "closed"}:
                raise Unavailable("the REST lookup could not account for an open batch")
            if pr["state"] == "open" and pr["base"]["ref"] == "main" and re.match(r"^\s*\[batch\]", pr["title"], re.I):
                revisions[number] = (pr["base"]["sha"], pr["head"]["sha"])
    if any(not GIT_SHA.fullmatch(oid or "") for pair in revisions.values() for oid in pair):
        raise Unavailable("missing or invalid immutable open batch revision")
    return revisions


def verified_git_batch_paths(oma, canonical, state_dir, state):
    """Use complete native diffs from the PR's own base and head; never credit an unreadable PR."""
    index = GitBatchPriority(oma, canonical, state_dir, directory="verified-batch-index")
    index.prepare_repo()
    if git_text(index.repo, "rev-parse", "--is-shallow-repository") != "false":
        raise Unavailable("verified batch priority requires complete Git commit ancestry")
    since = (dt.datetime.now(dt.UTC) - dt.timedelta(minutes=2)).strftime("%Y-%m-%dT%H:%M:%SZ")
    revisions = verified_batch_revisions(oma, canonical, state_dir)
    cache = state.setdefault("verified_git_batch_files", {})
    graphql_cache = state.get("competing_batch_files", {})
    for _ in range(4):
        for n, pair in revisions.items():
            previous = graphql_cache.get(str(n), {})
            if previous.get("identity", [])[:2] == list(pair):
                cache[str(n)] = {"revision": list(pair), "paths": previous["paths"]}
        missing = [(n, pair) for n, pair in revisions.items()
                   if cache.get(str(n), {}).get("revision") != list(pair)]
        for offset in range(0, len(missing), 50):
            group = missing[offset:offset + 50]
            oids = sorted({oid for _, pair in group for oid in pair})
            available = git(index.repo, "cat-file", "--batch-check=%(objectname) %(objecttype)",
                            data=("\n".join(oids) + "\n").encode(),
                            env=dict(os.environ, GIT_NO_LAZY_FETCH="1")).decode().splitlines()
            needed = [oid for oid, row in zip(oids, available, strict=True) if row != f"{oid} commit"]
            if needed:
                refs = [f"+{oid}:refs/verified-batches/{oid}" for oid in needed]
                git(index.repo, "fetch", "--no-tags", "--no-write-fetch-head", "--filter=tree:0", "origin",
                    *refs, timeout=600)
            for n, (base, head) in group:
                env = dict(os.environ, GIT_SHALLOW_FILE=os.devnull, GIT_NO_LAZY_FETCH="1")
                try:
                    common = git_text(index.repo, "merge-base", "--all", base, head, env=env).splitlines()
                except Unavailable:
                    # Tips in the signed checkout's shallow alternate can hide missing parents.
                    # Fetch their complete commit graph without negotiating from the incomplete tips.
                    git(index.repo, "fetch", "--refetch", "--filter=tree:0", "--no-tags",
                        "--no-write-fetch-head", "origin", base, head, timeout=600)
                    common = git_text(index.repo, "merge-base", "--all", base, head, env=env).splitlines()
                if len(common) != 1 or not GIT_SHA.fullmatch(common[0]):
                    raise Unavailable(f"no unique merge base for open PR {n}")
                names = git(index.repo, "diff", "--name-only", "--no-renames", "-z", common[0], head)
                paths = [p for p in names.decode("utf-8", "surrogateescape").split("\0")
                         if SOURCE_PATH.fullmatch(p)]
                cache[str(n)] = {"revision": [base, head], "paths": paths}
        # Include every opened, reopened or revised batch during the expensive pass.
        # Keeping a closed PR until the next full roster can only withhold a filing.
        next_since = (dt.datetime.now(dt.UTC) - dt.timedelta(minutes=2)).strftime("%Y-%m-%dT%H:%M:%SZ")
        revisions.update(verified_batch_revisions(oma, canonical, state_dir, since=since))
        if all(cache.get(str(n), {}).get("revision") == list(pair) for n, pair in revisions.items()):
            return {p for n in revisions for p in cache[str(n)]["paths"]}
        since = next_since
    raise Unavailable("open batch revisions kept changing during the native priority check")


class GitBatchPriority:
    """Use upstream's Git path index and refresh PRs updated during a run."""

    def __init__(self, oma, canonical, state_dir, directory="batch-index"):
        self.oma = oma
        self.canonical = canonical
        self.state_dir = state_dir
        self.repo = state_dir / directory
        self.paths = set()
        self.since = None

    def prepare_repo(self):
        if not (self.repo / ".git").is_dir():
            self.repo.mkdir(parents=True, exist_ok=True)
            git(self.repo, "init", "--quiet")
            git(self.repo, "remote", "add", "origin", f"https://github.com/{UPSTREAM}.git")
            objects = git_text(self.oma, "rev-parse", "--path-format=absolute", "--git-path", "objects")
            (self.repo / ".git/objects/info/alternates").write_text(objects + "\n")
        if git_text(self.repo, "remote", "get-url", "origin") != f"https://github.com/{UPSTREAM}.git":
            raise Unavailable("the batch index has an unexpected origin")

    def open_paths(self, state):
        previous = self.since
        since = (dt.datetime.now(dt.UTC) - dt.timedelta(minutes=2)).strftime("%Y-%m-%dT%H:%M:%SZ")
        self.prepare_repo()

        with tempfile.TemporaryDirectory(dir=self.state_dir, prefix="batch-paths-") as tmp:
            scratch = Path(tmp)
            queue = scratch / "queue.tsv"
            try:
                listed = open_competing_batches(updated_since=previous or "1970-01-01T00:00:00Z")
            except (Unavailable, KeyError, ValueError):
                if previous:
                    raise
                # The upstream helper can also produce the full listing via REST.
            else:
                queue.write_text("".join(f"{n} {(pr.get('author') or {}).get('login', '-')} {pr['createdAt']}\n"
                                         for n, pr in sorted(listed.items())))
            library = scratch / "batch_lib.sh"
            library.write_bytes(git_blob(self.oma, self.canonical, "tools/batch_lib.sh"))
            script = """
source "$1" || exit
WS=$2 REPO=$3
queue=$4 output=$5
[[ -f $queue ]] || list_open_batches "$queue" || exit
build_open_paths "$queue" "$output" || exit
[[ ! -e $output.partial && ! -s $output.missing ]]
"""
            env = dict(os.environ, BATCH_LIST_SECONDS="600", BATCH_MAP_SECONDS="900")
            coreutils = Path("/opt/homebrew/opt/coreutils/libexec/gnubin")
            if coreutils.is_dir():
                env["PATH"] = str(coreutils) + os.pathsep + env["PATH"]
            out = scratch / "paths.tsv"
            try:
                run("bash", "-uo", "pipefail", "-c", script, "oma-batch-paths", str(library), str(self.repo),
                    UPSTREAM, str(queue), str(out), timeout=1600, env=env)
            except Unavailable as error:
                missing = scratch / "paths.tsv.missing"
                if missing.is_file() and missing.stat().st_size:
                    raise Unavailable(f"GitHub batch index is missing {len(missing.read_text().splitlines())} PR heads") from error
                raise
            self.paths.update(path for line in out.read_text().splitlines()
                              if SOURCE_PATH.fullmatch(path := line.partition("\t")[0]))
        self.since = since
        return self.paths.copy()


def owner_pull_requests():
    search = f"repo:{UPSTREAM} is:pr is:open author:{OWNER} base:main sort:created-asc"
    cursor = None
    opened = {}
    count = None
    while True:
        page = publisher_graphql(BATCH_SEARCH.replace(" changedFiles", ""), filter=search, cursor=cursor)["search"]
        if count is None:
            count = page["issueCount"]
        if count != page["issueCount"] or type(count) is not int or not 0 <= count <= 1000:
            raise Unavailable("the upstream list of the owner's open PRs is incomplete")
        for row in page["nodes"]:
            if (row["number"] in opened or row["state"] != "OPEN" or row["baseRefName"] != "main"
                    or row["repository"]["nameWithOwner"].lower() != UPSTREAM
                    or row["author"]["login"].lower() != OWNER or not row.get("updatedAt")
                    or not all(GIT_SHA.fullmatch(row.get(key) or "") for key in ("baseRefOid", "headRefOid"))):
                raise Unavailable("GitHub returned an unexpected open PR")
            opened[row["number"]] = row
        if page["pageInfo"]["hasNextPage"] is False:
            break
        next_cursor = page["pageInfo"]["endCursor"]
        if not next_cursor or next_cursor == cursor or len(opened) >= count:
            raise Unavailable("GitHub returned incomplete open PR pagination")
        cursor = next_cursor
    if len(opened) != count:
        raise Unavailable("the upstream list of the owner's open PRs is incomplete")
    return opened


def local_pr_merge_base(oma, base, head):
    if not local_commit(oma, head) or not local_commit(oma, base):
        return None
    # The full fork's alternate object store may contain history hidden by
    # this checkout's shallow boundaries. Consult it without fetching history.
    env = dict(os.environ, GIT_SHALLOW_FILE=os.devnull, GIT_NO_LAZY_FETCH="1")
    result = run("git", "-C", str(oma), "merge-base", "--all", base, head, env=env, required=False)
    if result.returncode:
        return None
    common = result.stdout.decode().split()
    if common == [base] or common == [head]:
        return common[0]
    # With a shallow checkout a discovered older ancestor can mask a closer
    # one. The sole direct parent is definitive when it is on the observed base.
    parents = git_text(oma, "show", "-s", "--format=%P", head).split()
    return common[0] if len(common) == 1 and common == parents else None


def own_open_paths(math_work, archive_ref, state, active_batches, signed_oma=None):
    opened = owner_pull_requests()
    tracked = {int(batch["pr"].rsplit("/", 1)[1]) for batch in active_batches if batch.get("pr")}
    paths = set()
    archive_paths = {}
    archived_heads = {row["number"]: row["head"] for row in
                      repo_json(math_work, archive_ref, "archive_open_prs_20261202/manifest.json")}
    for entry in tree(math_work, archive_ref, ["archive_open_prs_20261202"]):
        match = re.fullmatch(r"archive_open_prs_20261202/pr_([0-9]+)/(.*)", entry)
        if match and SOURCE_PATH.fullmatch(match[2]):
            archive_paths.setdefault(int(match[1]), set()).add(match[2])
    missing = []
    for pr, row in opened.items():
        if pr in tracked:
            continue
        if pr in archive_paths and archived_heads.get(pr) == row["headRefOid"]:
            paths.update(archive_paths[pr])
            continue
        cache = state["external_prs"].get(str(pr))
        identity = [row["baseRefOid"], row["headRefOid"], row["updatedAt"]]
        if not cache or cache.get("identity") != identity:
            missing.append(row)
        else:
            paths.update(cache["files"])
    if signed_oma is not None:
        refs = [f"refs/pull/{row['number']}/head" for row in missing if not local_commit(signed_oma, row["headRefOid"])]
        if refs:
            try:
                git(signed_oma, "-c", "http.version=HTTP/1.1", "fetch", "--no-tags", "--no-write-fetch-head",
                    "--depth=2", "--filter=blob:none", "upstream", *refs, timeout=55)
            except Unavailable:
                pass  # The exact GitHub file lookup below still has to succeed.
    for row in missing:
        base, head = row["baseRefOid"], row["headRefOid"]
        common = local_pr_merge_base(signed_oma, base, head) if signed_oma is not None else None
        if common:
            files = git_text(signed_oma, "diff", "--name-only", "--no-renames", common, head).splitlines()
        else:
            query = ("query($id: ID!) { node(id: $id) { ... on PullRequest { %s"
                     " files(first:100) { totalCount pageInfo { hasNextPage } nodes { path changeType } } } } }"
                     % BATCH_FIELDS)
            try:
                exact = publisher_graphql(query, id=row["id"])["node"]
                expected = row | {"changedFiles": exact["changedFiles"]}
                same_open_batch(expected, exact)
                files = sorted(graphql_pr_paths(expected, exact["files"]))
            except (Unavailable, ValueError, KeyError, TypeError) as error:
                raise Unavailable(f"could not verify paths of upstream PR {row['number']}: {error}") from error
        state["external_prs"][str(row["number"])] = {"identity": [base, head, row["updatedAt"]], "files": files}
        paths.update(files)
    state["open_pr_count"] = len(opened)
    return paths


def known_open_batch_paths(math_work, main):
    if not tree(math_work, main, [BATCH_HOLDS]):
        return set()
    hold = repo_json(math_work, main, BATCH_HOLDS)
    files = hold["files"]
    if hold["upstream"] != UPSTREAM or any(not SOURCE_PATH.fullmatch(path) for path in files):
        raise ValueError("invalid archived batch holds")
    numbers = {number for prs in files.values() for number in prs}
    if any(type(n) is not int or n < 1 for n in numbers):
        raise ValueError("invalid upstream PR number in batch holds")
    if not numbers:
        return set()
    fields = " ".join(f"p{n}: pullRequest(number:{n}) {{ state baseRefName }}" for n in sorted(numbers))
    try:
        data = publisher_graphql('query { repository(owner:"lefttosolve2", name:"open-math-agents") { '
                                 + fields + " } }")
    except Unavailable:
        # Preserve these exact holds until GitHub confirms a closure.
        return set(files)
    repo = data.get("repository")
    if not isinstance(repo, dict) or any(not repo.get(f"p{n}") for n in numbers):
        return set(files)
    opened = {n for n in numbers if repo[f"p{n}"]["state"] == "OPEN" and repo[f"p{n}"]["baseRefName"] == "main"}
    return {path for path, prs in files.items() if opened.intersection(prs)}


def github_tree(oid):
    if not isinstance(oid, str) or not GIT_SHA.fullmatch(oid):
        raise Unavailable("GitHub returned an invalid tree identity")
    query = """query($oid: String!) {
      repository(owner: "lefttosolve2", name: "open-math-agents") {
        object(expression: $oid) { ... on Tree { oid entries { name type mode oid } } }
      }
    }"""
    result = publisher_graphql(query, oid=oid)["repository"]["object"]
    if not result or result.get("oid") != oid or not isinstance(result.get("entries"), list):
        raise Unavailable("GitHub did not return a complete canonical tree")
    entries = {}
    for row in result["entries"]:
        name, mode, kind, sha = row["name"], row["mode"], row["type"], row["oid"]
        if (not name or "/" in name or "\0" in name or name in entries
                or not GIT_SHA.fullmatch(sha or "") or type(mode) is not int or mode < 0):
            raise Unavailable("GitHub returned ambiguous canonical tree entries")
        entries[name] = {"sha": sha, "mode": f"{mode:o}".zfill(6), "type": kind}
    names = sorted(entries, key=lambda name: name.encode() + (b"/" if entries[name]["type"] == "tree" else b""))
    payload = b"".join(f"{int(entries[name]['mode'], 8):o} {name}\0".encode() + bytes.fromhex(entries[name]["sha"])
                       for name in names)
    if hashlib.sha1(f"tree {len(payload)}\0".encode() + payload).hexdigest() != oid:
        raise Unavailable("GitHub tree entries do not reconstruct the canonical object")
    return entries


def upstream_tree_snapshot(oma, canonical):
    # A signed submission sends only Lean files. An immutable remote tree can
    # establish their current occupancy without a new local Git commit.
    checked = checkout_commit(oma, f"{STATE_REF}/upstream")
    query = """query($oid: String!) {
      repository(owner: "lefttosolve2", name: "open-math-agents") {
        object(expression: $oid) { ... on Commit { oid tree { oid } } }
      }
    }"""
    commit = publisher_graphql(query, oid=canonical)["repository"]["object"]
    if not commit or commit.get("oid") != canonical:
        raise Unavailable("GitHub returned a different canonical commit")
    root = github_tree(commit["tree"]["oid"])
    cached_dirs = {}
    for line in git_text(oma, "ls-tree", checked).splitlines():
        meta, path = line.split("\t", 1)
        cached_dirs[path] = meta.split()[2]
    current_dirs = {path: entry["sha"] for path, entry in root.items() if entry["type"] == "tree"}
    cached = tree(oma, checked, SOURCE_DIRECTORIES)
    files = dict(cached)
    unavailable_dirs = {}
    for directory in SOURCE_DIRECTORIES:
        oid = current_dirs.get(directory)
        if oid == cached_dirs.get(directory):
            continue
        prefix = f"{directory}/"
        files = {path: blob for path, blob in files.items() if not path.startswith(prefix)}
        try:
            entries = github_tree(oid)
        except (Unavailable, ValueError, KeyError) as error:
            unavailable_dirs[directory] = str(error)
            continue
        for name, entry in entries.items():
            path = prefix + name
            if SOURCE_PATH.fullmatch(path) and entry["type"] == "blob" and entry["mode"] in {"100644", "100755"}:
                files[path] = entry["sha"]
    # Lean can load definitions transitively. Reuse the local checker only
    # when every trusted input tree is identical.
    checker_changes = [name for name in ("tools", "data", "content", "reductions", "statements")
                       if cached_dirs.get(name) != current_dirs.get(name)]
    changed_files = {path for path in cached.keys() | files.keys() if cached.get(path) != files.get(path)}
    return {"head": checked, "canonical": canonical, "files": files,
            "checker_changes": checker_changes, "changed_files": changed_files,
            "unavailable_directories": unavailable_dirs}


def github_main_ref(repository):
    query = """query($owner: String!, $name: String!) {
      repository(owner: $owner, name: $name) { nameWithOwner ref(qualifiedName: "refs/heads/main") {
        id name target { oid }
      } }
    }"""
    owner, name = repository.split("/")
    repo = publisher_graphql(query, owner=owner, name=name)["repository"]
    if (not repo or repo["nameWithOwner"].lower() != repository or not repo["ref"]
            or repo["ref"]["name"] != "main" or not GIT_SHA.fullmatch(repo["ref"]["target"]["oid"] or "")):
        raise Unavailable(f"GitHub did not confirm the main ref for {repository}")
    return repo["ref"]


def github_main(repository):
    return github_main_ref(repository)["target"]["oid"]


def signed_checkout(oma, state_dir):
    """Use a shallow canonical checkout without changing the owner's fork history."""
    checkout = state_dir / "signed-checkout.git"
    if checkout.is_dir():
        return checkout
    origin = git_text(oma, "remote", "get-url", "origin")
    if origin.removesuffix(".git") != f"https://github.com/{FORK}":
        raise Unavailable("unexpected origin for the publication checkout")
    objects = git_text(oma, "rev-parse", "--path-format=absolute", "--git-path", "objects")
    with tempfile.TemporaryDirectory(dir=state_dir, prefix="signed-git-") as temporary:
        repo = Path(temporary) / "checkout.git"
        run("git", "init", "--bare", "--quiet", str(repo))
        (repo / "objects/info/alternates").write_text(objects + "\n")
        git(repo, "remote", "add", "origin", origin)
        git(repo, "remote", "add", "upstream", f"https://github.com/{UPSTREAM}.git")
        git(repo, "config", "remote.upstream.promisor", "true")
        git(repo, "config", "remote.upstream.partialclonefilter", "blob:none")
        os.replace(repo, checkout)
    return checkout


def local_commit(oma, head):
    env = dict(os.environ, GIT_NO_LAZY_FETCH="1")
    return run("git", "-C", str(oma), "cat-file", "-e", f"{head}^{{commit}}",
               required=False, env=env).returncode == 0


def fetch_upstream(oma, allow_tree_snapshot=False):
    head = github_main(UPSTREAM)
    if not local_commit(oma, head):
        ref = f"{STATE_REF}/upstream"
        known = run("git", "-C", str(oma), "show-ref", "--verify", "--quiet", ref, required=False)
        options = ("--no-tags", "--no-write-fetch-head", "--filter=blob:none")
        remote = f"https://github.com/{UPSTREAM}.git"
        if allow_tree_snapshot:
            options += ("--depth=1",)
            remote = "upstream"
        elif known.returncode == 0:
            options += (f"--negotiation-tip={ref}",)
        try:
            git(oma, "-c", "http.version=HTTP/1.1", "-c", "fetch.negotiationAlgorithm=skipping",
                "fetch", *options, remote, head, timeout=55)
        except Unavailable:
            env = dict(os.environ, GIT_SSH_COMMAND="ssh -o BatchMode=yes -o ConnectTimeout=10 "
                                                  "-o ServerAliveInterval=10 -o ServerAliveCountMax=3")
            try:
                git(oma, "fetch", *options, f"git@github.com:{UPSTREAM}.git", head, timeout=85, env=env)
            except Unavailable:
                if not allow_tree_snapshot or known.returncode != 0:
                    raise
                return upstream_tree_snapshot(oma, head)
    git(oma, "update-ref", f"{STATE_REF}/upstream", head)
    return {"head": head, "files": tree(oma, head, SOURCE_DIRECTORIES)}


def fetch_context(args, allow_tree_snapshot=False):
    math = args.math_work
    oma = args.oma
    for checkout, expected in ((math, MATH_WORK), (oma, FORK)):
        actual = git_text(checkout, "remote", "get-url", "origin")
        if actual.removesuffix(".git") != f"https://github.com/{expected}":
            raise Unavailable(f"unexpected origin in {checkout}")
    if publisher_graphql("query { viewer { login } }")["viewer"]["login"].lower() != OWNER:
        raise Unavailable(f"GitHub CLI must be signed in as {OWNER}")
    git(math, "fetch", "--no-tags", "--no-write-fetch-head", "origin",
        f"+refs/heads/main:{STATE_REF}/main", f"+refs/heads/math-fleet-control:{STATE_REF}/control",
        f"+refs/heads/research/math-fleet/w*:{STATE_REF}/workers/w*",
        f"+refs/heads/archive/open-prs-20261202:{STATE_REF}/archived-prs", timeout=80)
    main = checkout_commit(math, f"{STATE_REF}/main")
    control = repo_json(math, f"{STATE_REF}/control", CONTROL)
    return main, control, fetch_upstream(oma, allow_tree_snapshot)


def summarize(state):
    return {
        "last_run": state.get("last_run"), "error": state.get("error"),
        "upstream_snapshot": state.get("upstream_snapshot"),
        "open_pr_count": state.get("open_pr_count"),
        "fork_main": state.get("fork_main"),
        "available_handoffs": state.get("candidate_count"), "earlier_pr_files": state.get("earlier_pr_files"),
        "handoff_status": state.get("handoff_status"),
        "batches": [
            {key: batch[key] for key in ("branch", "head", "status", "landed", "pr", "error", "next_attempt") if key in batch}
            | {"files": len(batch["files"])}
            for batch in state["batches"].values()
        ],
        "checked_candidates": len(state["receipts"]),
        "site_submissions": state.get("site_submissions", {}),
        "dependency_recovery": state.get("dependency_recovery"),
    }


def fork_main_tip(oma):
    try:
        return github_main(FORK)
    except (Unavailable, ValueError, KeyError):
        pass
    return fork_tip(oma, "main")


def fast_forward_fork_on_github(before, canonical):
    try:
        gh_json("--method", "PATCH", f"repos/{FORK}/git/refs/heads/main", "-f", f"sha={canonical}",
                "-F", "force=false")
    except (Unavailable, ValueError):
        ref = github_main_ref(FORK)
        # The REST request may have succeeded or another publisher may have
        # advanced the fork. Retry only from the head we originally observed.
        if ref["target"]["oid"] == before:
            mutation = """mutation($ref: ID!, $head: GitObjectID!) {
              updateRef(input: {refId: $ref, oid: $head, force: false}) { ref { target { oid } } }
            }"""
            publisher_graphql(mutation, ref=ref["id"], head=canonical)


def sync_fork_main(oma, canonical, dry_run):
    before = fork_main_tip(oma)
    if before == canonical:
        return {"status": "current", "head": canonical}
    if not before:
        return {"status": "manual reconciliation", "head": before, "upstream": canonical}
    has_commit = local_commit(oma, canonical)
    if has_commit and run("git", "-C", str(oma), "merge-base", "--is-ancestor", before, canonical,
                          required=False).returncode:
        return {"status": "manual reconciliation", "head": before, "upstream": canonical}
    if dry_run:
        status = "fast-forward available" if has_commit else "waiting for fast-forward verification"
        return {"status": status, "head": before, "upstream": canonical}
    try:
        if has_commit:
            run("git", "-C", str(oma), "push", "origin", f"{canonical}:refs/heads/main",
                timeout=55, required=False)
        else:
            # The upstream commit is in GitHub's fork network. Ask GitHub to
            # verify the fast-forward when the full checkout lacks the commit.
            fast_forward_fork_on_github(before, canonical)
    except (Unavailable, ValueError, KeyError):
        pass  # Read the actual remote ref after an uncertain response.
    after = fork_main_tip(oma)
    return {"status": "current" if after == canonical else "retry", "head": after, "upstream": canonical}



def load_dependency_recovery(math_work, main):
    """Load the individually bound children of the original Green14 signed submission."""
    manifest_path = DEPENDENCY_RETRIES
    if not tree(math_work, main, [manifest_path]):
        return None
    plan = repo_json(math_work, main, manifest_path)
    keys = {"schema_version", "submission", "source_batch", "archive_root", "files"}
    archive_root = f"{RECOVERY}/followup/green14"
    if (not isinstance(plan, dict) or set(plan) != keys
            or type(plan["schema_version"]) is not int or plan["schema_version"] != 1
            or plan["submission"] != "7719e93de7a058b756cf5aac" or plan["archive_root"] != archive_root
            or not isinstance(plan["files"], list) or len(plan["files"]) != 73):
        raise ValueError("invalid Green14 dependency recovery manifest")

    batch = plan["source_batch"]
    if (not isinstance(batch, dict) or set(batch) != {"branch", "head", "base", "files"}
            or batch["branch"] != "oma/batch-20261203-041200-c20e"
            or batch["head"] != "3068e3a67b9dc1d8f3383aa8c026fce1603d7a2f"
            or batch["base"] != "f6ec3c6df0c893033ce2e71a42890c0e9ee359bd"
            or not isinstance(batch["files"], dict) or len(batch["files"]) != 76):
        raise ValueError("invalid source batch for Green14 recovery")
    # Bind the complete original inventory, including the three files outside the retry list.
    inventory = json.dumps(batch["files"], sort_keys=True, separators=(",", ":")).encode()
    if sha256(inventory) != "db93a664db32aa062d0fdb31ce5c9d366bff122c78d9a4dd09ab8993fff242af":
        raise ValueError("the original Green14 batch inventory changed")

    text_fields = {"path", "git_blob", "sha256", "source", "receipt", "receipt_sha256", "target", "reason"}
    rows, paths, sequences = [], set(), set()
    for row in plan["files"]:
        if (not isinstance(row, dict) or set(row) != text_fields | {"seq", "prerequisite"}
                or any(not isinstance(row[key], str) for key in text_fields)
                or type(row["seq"]) is not int or row["seq"] < 1):
            raise ValueError("invalid dependency retry entry")
        path = row["path"]
        parent = row["prerequisite"]
        if (path in paths or row["seq"] in sequences or not SOURCE_PATH.fullmatch(path)
                or not path.startswith(("proofs/", "reductions/"))
                or batch["files"].get(path) != row["git_blob"] or not DIGEST.fullmatch(row["sha256"])
                or not DIGEST.fullmatch(row["receipt_sha256"]) or row["source"] != f"{archive_root}/{path}"
                or not row["receipt"].startswith(f"{archive_root}/receipts/")
                or not isinstance(parent, dict) or set(parent) != {"path", "git_blob"}):
            raise ValueError(f"invalid dependency retry bindings for {path}")
        stem = Path(path).stem
        if path.startswith("reductions/"):
            target, _, revision = stem.rpartition(".")
            if not re.fullmatch(r"R[1-9][0-9]*", revision):
                raise ValueError(f"invalid reduction revision for {path}")
            reason = f"lint: unknown reduction target {target}"
        else:
            target = stem
            reason = None
        parent_id, _, hypothesis = target.rpartition(".")
        if (not re.fullmatch(r"H[1-9][0-9]*", hypothesis)
                or not re.fullmatch(r"Green14\.W_3_15(?:\.R[1-9][0-9]*\.H[1-9][0-9]*)*\.R[1-9][0-9]*",
                                    parent_id)):
            raise ValueError(f"unrecognized Green14 hypothesis in {path}")
        parent_path = f"reductions/{parent_id}.lean"
        if reason is None:
            reason = f"lint: a step needs its reduction merged first: wait for {parent_path} on main before filing {path}"
        if (row["target"] != target or row["reason"] != reason or parent["path"] != parent_path
                or parent_path not in batch["files"] or parent["git_blob"] != batch["files"][parent_path]):
            raise ValueError(f"incorrect rejected target or canonical prerequisite for {path}")

        candidate = archive_candidate(math_work, main, archive_root, path, row["source"], row["sha256"],
                                      row["receipt"], row["receipt_sha256"])
        raw = candidate["source"]
        expected_blob = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
        verdict = accepted_receipt(git_blob(math_work, main, row["receipt"]), path)
        if expected_blob != row["git_blob"] or verdict.get("prerequisite") != parent_path:
            raise ValueError(f"archived checker inputs disagree with the dependency retry for {path}")
        rows.append({**row, **candidate})
        paths.add(path)
        sequences.add(row["seq"])
    return {**plan, "files": rows}


def dependency_receipt_matches(record, row, plan):
    """Confirm one exact terminal outcome in the live signed submission returned by the site."""
    if (not isinstance(record, dict) or record.get("state") != "live"
            or record.get("id") != plan["submission"] or record.get("handle") != OWNER
            or not isinstance(record.get("manifest"), str) or not isinstance(record.get("signature"), str)
            or not isinstance(record.get("receipts"), list)):
        return False
    signature = record["signature"].strip().splitlines()
    if (len(signature) < 3 or signature[0] != "-----BEGIN SSH SIGNATURE-----"
            or signature[-1] != "-----END SSH SIGNATURE-----"):
        return False
    lines = record["manifest"].splitlines()
    file_prefix = f"file {row['path']} "
    file_line = f"{file_prefix}{row['git_blob']} {row['sha256']}"
    if (lines[:2] != ["lefttosolve submission v1", f"handle {OWNER}"]
            or [line for line in lines if line.startswith(file_prefix)] != [file_line]):
        return False
    matches = []
    for receipt in record["receipts"]:
        if not isinstance(receipt, dict):
            return False
        if receipt.get("seq") == row["seq"] or receipt.get("path") == row["path"]:
            matches.append(receipt)
    if len(matches) != 1:
        return False
    expected = {"seq": row["seq"], "path": row["path"], "gitBlob": row["git_blob"],
                "sha256": row["sha256"], "handle": OWNER, "submission": plan["submission"],
                "state": "rejected", "reason": row["reason"]}
    return type(matches[0].get("seq")) is int and all(matches[0].get(key) == value for key, value in expected.items())


def dependency_proof_paths(row):
    """Exact proof paths from this hypothesis through its enclosing reduction targets."""
    target = row["target"]
    paths = [f"proofs/{target}.lean"]
    for step in reversed(list(re.finditer(r"\.R[1-9][0-9]*\.H[1-9][0-9]*(?=\.|$)", target))):
        paths.append(f"proofs/{target[:step.start()]}.lean")
    return paths


def dependency_parent_current(row, upstream):
    """Require the exact parent and a vacant child with no canonical direct proof covering it."""
    child = row["path"]
    parent = row["prerequisite"]
    proofs = dependency_proof_paths(row)
    paths = {parent["path"], child, *proofs}
    return (not upstream.get("checker_changes") and upstream_paths_known(upstream, paths)
            and paths.isdisjoint(upstream.get("changed_files", ()))
            and upstream["files"].get(parent["path"]) == parent["git_blob"]
            and child not in upstream["files"] and not any(proof in upstream["files"] for proof in proofs))


def dependency_reserved_paths(math_work, rows):
    """Check both exact-task registries, including a reduction's actual target."""
    operations = f"{STATE_REF}/operations"
    git(math_work, "fetch", "--no-tags", "--no-write-fetch-head", "origin",
        f"+refs/heads/math-fleet-control:{STATE_REF}/control",
        f"+refs/heads/agent-operations:{operations}", timeout=45)
    legacy = repo_json(math_work, f"{STATE_REF}/control", CONTROL)["targets"]
    tasks = repo_json(math_work, operations, "research/agent-operations/CONTROL.json")["tasks"]
    reserved = set()
    for row in rows:
        for target in {row["target"], Path(row["path"]).stem}:
            task = tasks.get(f"lefttosolve:{target}", {})
            expiry = task.get("expires_at")
            if (target_reserved(legacy.get(target, {}))
                    or (expiry is not None and dt.datetime.fromisoformat(expiry) > dt.datetime.now(dt.UTC))):
                reserved.add(row["path"])
    return reserved


def dependency_spent_paths(state, plan):
    """A second confirmed signed filing consumes an approved retry."""
    approved = {(row["path"], row["git_blob"]) for row in plan["files"]}
    return {row["path"] for row in state.get("site_receipt_origins", [])
            if row["submission"] != plan["submission"]
            and (row["path"], row["gitBlob"]) in approved}


def record_dependency_coverage(report, plan, state, snapshot):
    """Record the canonical direct proof that obviates each unspent retry."""
    spent = dependency_spent_paths(state, plan)
    report["consumed"] = len(spent)
    # Evidence is for this snapshot only. A later removal reopens an unspent retry.
    known = upstream_paths_known(snapshot, ["proofs/"])
    report["superseded_at"] = snapshot.get("canonical", snapshot["head"]) if known else None
    superseded = {}
    if known:
        for row in plan["files"]:
            if row["path"] in spent:
                continue
            for path in dependency_proof_paths(row):
                blob = snapshot["files"].get(path)
                if isinstance(blob, str) and GIT_SHA.fullmatch(blob):
                    superseded[row["path"]] = {"proof": path, "git_blob": blob}
                    break
    report["superseded"] = superseded
    return spent


def retire_dependency_source(plan, state):
    """Freeze only the explicitly bound original batch; retain its dedup history."""
    if plan is None:
        return set()
    source = plan["source_batch"]
    batch = state["batches"].get(source["branch"])
    if batch is not None:
        if (batch.get("head") != source["head"] or batch.get("base") != source["base"]
                or batch.get("files") != source["files"]):
            raise Unavailable("the prerequisite recovery batch no longer matches its reviewed inventory")
        batch["status"] = "retired"
        batch["retirement"] = "individual dependency recovery; original signed filing preserved"
    return set(source["files"].items())


def recover_dependencies(args, main, control, upstream, state_file, state, plan, site, site_active):
    """Recheck approved terminal prerequisite failures one canonical level at a time."""
    if plan is None:
        return False
    report = {"as_of": timestamp(), "source_submission": plan["submission"], "approved": len(plan["files"]),
              "status": "awaiting live signed queue"}
    state["dependency_recovery"] = report
    spent = record_dependency_coverage(report, plan, state, upstream)
    if len(spent) + len(report["superseded"]) == len(plan["files"]):
        report.update(status="no remaining dependency retries", eligible=0)
        return False
    if site is None:
        return False
    if upstream.get("checker_changes"):
        report["status"] = "awaiting current checker inputs"
        return False
    code, original = site_request(f"/api/submissions/{plan['submission']}")
    if code != 200:
        raise Unavailable(f"the original dependency receipt is unavailable (HTTP {code})")
    source = plan["source_batch"]
    other_batches = {path for batch in state["batches"].values()
                     if not (batch["branch"] == source["branch"] and batch["head"] == source["head"])
                     and batch.get("status") not in {"retired", "closed", "landed", "dependency_recovery_hold"}
                     for path in batch["files"]}
    # Passing no tracked batches ensures their open PRs are checked as well.
    occupied = own_open_paths(args.math_work, f"{STATE_REF}/archived-prs", state, [], args.oma)
    occupied.update(known_open_batch_paths(args.math_work, main))
    occupied.update(other_batches)
    occupied.update(site_active)
    occupied.update(spent)
    occupied.update(dependency_reserved_paths(args.math_work, plan["files"]))
    candidates = []
    for row in plan["files"]:
        cached = state["receipts"].get(row["digest"], {})
        if (row["path"] in occupied or not dependency_parent_current(row, upstream)
                or not dependency_receipt_matches(original, row, plan)
                or (cached.get("status") in {"rejected", "fault"}
                    and cached.get("next_attempt", 0) > time.time())):
            continue
        candidates.append(row)
    if candidates:
        priority = set(earlier_paths([row["path"] for row in candidates]))
        priority.update(site_earliest([row["path"] for row in candidates]))
        candidates = [row for row in candidates if row["path"] not in priority]
    report.update(status="awaiting prerequisites or filing priority" if not candidates else "ready for checker",
                  eligible=len(candidates))
    if args.dry_run or not candidates:
        return False
    accepted = fresh_checks(args.oma, upstream, args.state_dir, args.formal_conjectures, candidates,
                            state["receipts"])
    report["freshly_accepted"] = len(accepted)
    if not accepted:
        report["status"] = "awaiting accepted fresh check"
        return False

    current = fetch_upstream(args.oma, True)
    # Checking can take minutes. Refresh every authority before preparing a send.
    active, _ = site_submissions(args.state_dir, state, False)
    occupied = own_open_paths(args.math_work, f"{STATE_REF}/archived-prs", state, [], args.oma)
    occupied.update(known_open_batch_paths(args.math_work, main))
    occupied.update(active)
    occupied.update(record_dependency_coverage(report, plan, state, current))
    occupied.update(dependency_reserved_paths(args.math_work, accepted.values()))
    occupied.update(earlier_paths(accepted))
    occupied.update(site_earliest(accepted))
    code, settings = site_request("/api/submit")
    if (code != 200 or settings.get("mode") != "live" or not settings.get("enabled")
            or not settings.get("receipts", {}).get("open")):
        report["status"] = "live queue changed during checking"
        return False
    code, original = site_request(f"/api/submissions/{plan['submission']}")
    if code != 200:
        raise Unavailable(f"the original dependency receipt is unavailable (HTTP {code})")
    accepted = {path: row for path, row in accepted.items()
                if path not in occupied and dependency_parent_current(row, current)
                and dependency_receipt_matches(original, row, plan)}
    if not accepted:
        report["status"] = "prerequisite or filing priority changed during checking"
        return False
    # The temporary retry never enters the ordinary batch journal. The signed
    # submission index is written before POST and governs ambiguous sends.
    batch = prepare_batch(args.oma, upstream["head"], accepted, args.state_dir)

    def before_post():
        try:
            latest = fetch_upstream(args.oma, True)
            record_dependency_coverage(report, plan, state, latest)
            return (all(dependency_parent_current(row, latest) for row in accepted.values())
                    and check_batch_inputs(args.oma, latest["head"], batch))
        except (Unavailable, ValueError, KeyError) as error:
            report["error"] = str(error)
            return False

    live_site = dict(site, limits=settings["limits"], before_post=before_post)
    sent = consider_batch(args.math_work, args.oma, current, batch, state_file, state,
                          True, occupied, site=live_site)
    report.update(status=batch["status"], files=batch["files"])
    if batch.get("site_submission"):
        report["submission"] = batch["site_submission"]
    if batch.get("error"):
        report["error"] = batch["error"]
    return sent


def publish(args, state_file, state, priority_paths=None):
    site, site_active, site_history = None, set(), set()
    fork_checkout = args.oma
    if getattr(args, "site_key", None) is not None:
        site_active, site_history = site_submissions(args.state_dir, state, args.dry_run)
        if not args.dry_run:
            write_json(state_file, state)
        code, settings = site_request("/api/submit")
        if code != 200 or settings.get("mode") not in {"live", "shadow"}:
            raise Unavailable(f"Left to Solve did not confirm its submission mode (HTTP {code})")
        if settings["mode"] == "live":
            if not settings.get("enabled") or not settings.get("receipts", {}).get("open"):
                raise Unavailable("Left to Solve's live submission queue is closed")
            site = {"key": args.site_key, "limits": settings["limits"], "directory": args.state_dir}
            args = argparse.Namespace(**(vars(args) | {"oma": signed_checkout(fork_checkout, args.state_dir)}))
    main, control, upstream = fetch_context(args, site is not None)
    load_starter_batches(args.math_work, args.oma, main, state["batches"])
    try:
        load_verified_fork(args.math_work, args.oma, main, state["batches"], shallow=site is not None)
        state.pop("verified_fork_error", None)
    except (Unavailable, ValueError, KeyError) as error:
        state["verified_fork_error"] = str(error)
    dependency_plan = load_dependency_recovery(args.math_work, main)
    dependency_history = retire_dependency_source(dependency_plan, state)
    state.pop("error", None)
    canonical = upstream.get("canonical", upstream["head"])
    checker_changes = upstream.get("checker_changes", [])
    unavailable_dirs = upstream.get("unavailable_directories", {})
    state["upstream_snapshot"] = {"canonical": canonical, "checkout": upstream["head"],
                                  "checker_changes": checker_changes,
                                  "unavailable_directories": unavailable_dirs}
    if canonical != upstream["head"]:
        state["fork_main"] = {"status": "waiting for Git fetch", "upstream": canonical}
    else:
        try:
            state["fork_main"] = sync_fork_main(fork_checkout, upstream["head"], args.dry_run)
        except Unavailable as error:
            state["fork_main"] = {"status": "retry", "error": str(error)}
    try:
        if recover_dependencies(args, main, control, upstream, state_file, state,
                                dependency_plan, site, site_active):
            return
    except (Unavailable, ValueError, KeyError) as error:
        # A problem in this recovery queue must not stall unrelated handoffs.
        # consider_batch handles an uncertain POST itself and returns True.
        state.setdefault("dependency_recovery", {}).update(status="waiting", error=str(error))
    for batch in state["batches"].values():
        batch.setdefault("status", "ready")
    batches = [batch for batch in state["batches"].values()
               if batch["status"] != "retired" and (site is not None or not batch.get("signed_checkout"))]
    if not priority_paths:
        if site is None:
            priority_paths = GitBatchPriority(args.oma, upstream["head"], args.state_dir).open_paths
        else:
            # The live receipt checker evaluates earlier upstream batches
            # before landing, including batches whose diffs are unavailable.
            priority_paths = lambda _: known_open_batch_paths(args.math_work, main)
    open_paths = own_open_paths(args.math_work, f"{STATE_REF}/archived-prs", state, batches,
                                args.oma if site is not None else None)
    try:
        open_paths.update(priority_paths(state))
    except Unavailable:
        for batch in batches:
            if not upstream_paths_known(upstream, batch["files"]):
                continue
            try:
                record_status(batch, upstream["files"], existing_pr(batch["branch"]))
            except (Unavailable, ValueError, KeyError):
                continue
        raise
    sent = False
    for batch in batches:
        files = set(batch["files"].items())
        if files & dependency_history:
            # A cached ready batch must not bypass the signed recovery lane.
            # Keep an existing open PR covered; only split a closed/unsent batch.
            try:
                pr = existing_pr(batch["branch"])
                if pr and pr["state"] == "open":
                    record_status(batch, upstream["files"], pr)
                else:
                    batch["status"] = "dependency_recovery_hold"
            except (Unavailable, ValueError, KeyError) as error:
                failure(batch, error)
            continue
        if files <= site_history:
            batch["status"] = "site_tracked"
            if upstream_paths_known(upstream, batch["files"]):
                record_status(batch, upstream["files"], None)
            batch.pop("error", None)
            continue
        if files & site_history or site_active.intersection(batch["files"]):
            batch["status"] = "site_overlap"
            continue
        try:
            sent = consider_batch(args.math_work, args.oma, upstream, batch, state_file, state,
                                  not args.dry_run and not sent and not checker_changes,
                                  open_paths, priority_paths, site) or sent
        except (Unavailable, ValueError, KeyError) as error:
            if time.time() >= batch["next_attempt"]:
                failure(batch, error)
    covered = {path for batch in batches for path in batch["files"]
               if batch["status"] not in RECHECK | {"closed", "landed", "pr_head_changed", "site_tracked"}}
    covered.update(path for batch in batches if batch.get("verified_fork") for path in batch["files"])
    covered.update(open_paths)
    covered.update(site_active)
    historical_blobs = {(path, oid) for batch in batches if batch["status"] not in RECHECK
                        for path, oid in batch["files"].items()}
    historical_blobs.update(site_history)
    historical_blobs.update(dependency_history)
    active_targets = {target for target, entry in control["targets"].items() if target_reserved(entry)}
    candidates = {}
    archive = tuple(archived_ready(args.math_work, main))
    paired = {row["path"]: row["paired_paths"] for row in archive if "paired_paths" in row}
    sources = (*checked_worker_candidates(args.math_work, control), *archive,
               *retired_ready(args.math_work, main),
               *recheck_candidates(args.oma, batches))
    for row in sources:
        path, raw = row["path"], row["source"]
        blob = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
        cached = state["receipts"].get(row["digest"], {})
        current_blob = upstream["files"].get(path)
        if (path in covered or Path(path).stem in active_targets or (path, blob) in historical_blobs
                or current_blob == blob or (current_blob and not path.startswith("proofs/"))
                or (cached.get("status") == "upstream_incumbent" and cached.get("incumbent") == current_blob)
                or retry_cooling_down(cached, row, args.state_dir)):
            continue
        if path in paired:
            row = dict(row, paired_paths=paired[path])
        candidates.setdefault(path, row)
    state["candidate_count"] = len(candidates)
    state["handoff_status"] = {"as_of": timestamp(), "candidates": len(candidates)}
    if sent or not candidates:
        return
    # When a recent batch is waiting for the provider, preserve a newly
    # discovered handoff and collect it on a later run after the lookup works.
    earlier_prs = earlier_paths(candidates)
    state["earlier_pr_files"] = earlier_prs
    earlier_receipts = site_earliest(candidates) if site is not None else set()
    competitors = set(earlier_prs) | earlier_receipts
    eligible = [row for path, row in candidates.items() if path not in competitors and
                (path not in upstream["files"] or path.startswith("proofs/"))]
    changed_files = upstream.get("changed_files", ())
    checkable = [] if checker_changes else [row for row in eligible if row["path"] not in changed_files
                                           and upstream_paths_known(upstream, [row["path"]])]
    staged = {row["path"] for row in checkable}
    unblocked = [row for row in checkable if not waiting_for_prerequisite(row, upstream["files"], staged)]
    # Count all complete groups independently of this run's checker budget.
    ready = check_inputs(unblocked, upstream["files"], limit=len(unblocked))
    state["handoff_status"].update(earlier_pull_request_files=len(earlier_prs),
                                   earlier_receipt_files=len(earlier_receipts),
                                   held_for_filing_order=len(competitors),
                                   awaiting_git_checkout=len(eligible) - len(checkable),
                                   awaiting_prerequisite=len(checkable) - len(unblocked),
                                   awaiting_submission_group=len(unblocked) - len(ready),
                                   ready_for_checker=len(ready))
    if args.dry_run:
        return
    accepted = fresh_checks(args.oma, upstream, args.state_dir, args.formal_conjectures, unblocked, state["receipts"])
    if accepted:
        batch = prepare_batch(args.oma, upstream["head"], accepted, args.state_dir)
        if site is not None:
            batch["signed_checkout"] = True
        state["batches"][batch["branch"]] = batch
        write_json(state_file, state)
        try:
            current = fetch_upstream(args.oma, site is not None)
            consider_batch(args.math_work, args.oma, current, batch, state_file, state,
                           not current.get("checker_changes"), open_paths, priority_paths, site)
        except (Unavailable, ValueError, KeyError) as error:
            failure(batch, error)


def install(args):
    # Keep the executable and status under the owner's account. The LaunchAgent
    # uses the already authenticated gh session and stores no GitHub token.
    state = args.state_dir
    state.mkdir(parents=True, mode=0o700, exist_ok=True)
    script = state / "oma_publish.py"
    path = Path.home() / "Library/LaunchAgents" / f"{LABEL}.plist"
    path.parent.mkdir(parents=True, exist_ok=True)
    domain = f"gui/{os.getuid()}"
    program = [sys.executable, str(script), "--math-work", str(args.math_work),
               "--oma", str(args.oma), "--formal-conjectures", str(args.formal_conjectures),
               "--state-dir", str(state), "--site-key", str(args.site_key)]
    bin_path = os.pathsep.join(dict.fromkeys([
        str(Path(sys.executable).parent), "/opt/homebrew/bin", "/usr/local/bin",
        str(Path.home() / ".elan/bin"), "/usr/bin", "/bin", "/usr/sbin", "/sbin",
    ]))
    plist = {
        "Label": LABEL, "ProgramArguments": program, "RunAtLoad": True, "StartInterval": INTERVAL,
        "SoftResourceLimits": {"NumberOfFiles": 16384},
        "StandardOutPath": str(state / "publisher.log"), "StandardErrorPath": str(state / "publisher.log"),
        "EnvironmentVariables": {"PATH": bin_path, "GH_PROMPT_DISABLED": "1", "GIT_TERMINAL_PROMPT": "0"},
    }
    if path.exists():
        previous = plistlib.loads(path.read_bytes())
        if previous.get("ProgramArguments", [None, None])[1] != str(script):
            raise Unavailable("an existing LaunchAgent uses this label with a different script")
    temporary = state / "oma_publish.py.new"
    temporary.write_bytes(Path(__file__).read_bytes())
    os.replace(temporary, script)
    if run("launchctl", "print", f"{domain}/{LABEL}", required=False).returncode == 0:
        run("launchctl", "bootout", f"{domain}/{LABEL}")
    with path.open("wb") as stream:
        plistlib.dump(plist, stream)
    run("plutil", "-lint", str(path))
    run("launchctl", "bootstrap", domain, str(path))
    print(f"Installed {LABEL}. State and logs: {state}")


def main():
    home = Path.home()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--math-work", type=Path, default=home / "math-work")
    parser.add_argument("--oma", type=Path, default=home / "open-math-agents")
    parser.add_argument("--formal-conjectures", type=Path)
    parser.add_argument("--site-key", type=Path, default=home / ".ssh/id_rsa.pub")
    parser.add_argument("--state-dir", type=Path, default=home / "Library/Application Support/math-work-publisher")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--install", action="store_true", help="install the periodic macOS LaunchAgent")
    mode.add_argument("--status", action="store_true", help="print the last durable publisher status")
    mode.add_argument("--dry-run", action="store_true", help="read and reconcile without posting or pushing")
    args = parser.parse_args()
    args.formal_conjectures = (args.formal_conjectures or args.oma / ".oma/formal-conjectures").resolve()
    args.state_dir = args.state_dir.resolve()
    args.math_work = args.math_work.resolve()
    args.oma = args.oma.resolve()
    args.site_key = args.site_key.expanduser().resolve()
    if args.install:
        install(args)
        return
    args.state_dir.mkdir(parents=True, mode=0o700, exist_ok=True)
    state_file = args.state_dir / "state.json"
    if args.status:
        if state_file.exists():
            print(json.dumps(summarize(json.loads(state_file.read_bytes())), indent=2, sort_keys=True))
        else:
            print("The publisher has yet to record its first run.")
        return
    with (args.state_dir / "run.lock").open("a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print("The publisher already has a run in progress.")
            return
        state = json.loads(state_file.read_bytes()) if state_file.exists() else {
            "version": 1, "batches": {}, "receipts": {}, "external_prs": {},
        }
        state["last_run"] = timestamp()
        try:
            publish(args, state_file, state)
        except (Unavailable, ValueError, KeyError) as error:
            state["error"] = str(error)
        if not args.dry_run:
            write_json(state_file, state)
        print(json.dumps(summarize(state), sort_keys=True))


if __name__ == "__main__":
    main()
