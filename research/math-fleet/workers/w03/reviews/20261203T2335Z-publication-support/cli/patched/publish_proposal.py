#!/usr/bin/env python3
"""Publish exactly the preserved MO474969 proposal using existing gh/git access.

Default: prepare and validate locally. --publish: at most one normal push and
one PR creation. --reconcile-pr: verify an existing PR with remote reads only.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
from datetime import datetime, timezone

PACKAGE = Path(__file__).resolve().parent
OWNER = "tharunekam"
FORK = OWNER + "/open-math-agents"
UPSTREAM = "lefttosolve2/open-math-agents"
BRANCH = "math-fleet/proposal/mo-474969-924dd6484693"
REF = "refs/heads/" + BRANCH
PROPOSAL_PATH = "content/proposals/mo-474969.json"
TITLE = "Problem proposal: A binomially weighted product inequality for factorial ratios"
PROPOSAL_SHA256 = "924dd6484693ad0347e0d2f1e9a81eee4eae3d88c9254d75b3b599e9814cdac9"
PROPOSAL_BLOB = "9bfd340fae10eb604d805fb451a63544a02d019d"
PR_BODY_SHA256 = "93795a4b185f13cae9b86dc7a50d6336a54df7bffe8e7b3fe0389becd5b72983"
SHA_RE = re.compile(r"^[0-9a-f]{40}$")
PR_BODY = PACKAGE / "PR_BODY.md"


class Stop(RuntimeError):
    pass


def utc():
    return datetime.now(timezone.utc).isoformat()


def save_json(path, data):
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def checked_single_add(text):
    if text.strip().splitlines() != ["A\t" + PROPOSAL_PATH]:
        raise Stop("The change is not exactly the one added proposal file.")


def checked_ref(body):
    if not isinstance(body, dict) or body.get("ref") != REF:
        raise Stop("Exact-ref read returned a different or malformed reference.")
    obj = body.get("object")
    value = obj.get("sha") if isinstance(obj, dict) else None
    if not isinstance(value, str) or not SHA_RE.fullmatch(value) or obj.get("type") != "commit":
        raise Stop("Exact branch does not point to a readable commit.")
    return value


def checked_search(body):
    if not isinstance(body, dict) or body.get("incomplete_results") is not False:
        raise Stop("PR search was incomplete or unreadable; no write is permitted.")
    count = body.get("total_count")
    items = body.get("items")
    if not isinstance(count, int) or count < 0 or not isinstance(items, list):
        raise Stop("Malformed PR search result.")
    if count:
        urls = [x.get("html_url", "") for x in items if isinstance(x, dict)]
        raise Stop("A pre-existing target/title PR was found; inspect it instead: " +
                   ", ".join(urls[:10]))
    if items:
        raise Stop("Contradictory PR search result.")


def checked_pr(pr, head):
    if not isinstance(pr, dict):
        raise Stop("PR readback is not an object.")
    author = pr.get("user")
    refs = [pr.get("head"), pr.get("base")]
    if (not isinstance(author, dict) or not isinstance(author.get("login"), str) or
        any(not isinstance(ref, dict) or not isinstance(ref.get("repo"), dict) for ref in refs)):
        raise Stop("PR author or head/base repository metadata is malformed.")
    head_ref, base_ref = refs
    want = [
        (pr.get("state") == "open", "PR is not open"),
        (pr.get("draft") is False, "PR is a draft or draft state is unreadable"),
        (pr.get("title") == TITLE, "PR title differs"),
        (author["login"].lower() == OWNER, "PR author differs"),
        (head_ref.get("ref") == BRANCH, "PR branch differs"),
        (head_ref.get("sha") == head, "PR head differs"),
        (head_ref["repo"].get("full_name") == FORK,
         "PR head repository differs"),
        (base_ref.get("ref") == "main", "PR base branch differs"),
        (base_ref["repo"].get("full_name") == UPSTREAM,
         "PR base repository differs"),
        (pr.get("changed_files") == 1, "PR does not report exactly one changed file"),
    ]
    for okay, message in want:
        if not okay:
            raise Stop(message + "; no further mutation is permitted.")


class Runner:
    def __init__(self, run_dir):
        self.run_dir = run_dir
        self.counter = 0
        self.worktree = run_dir / "worktree"
        self.body_snapshot = run_dir / "PR_BODY.md"
        self.current_stage = "initialization"

    def run(self, label, args, cwd=None, input_bytes=None, timeout=90, check=True):
        self.counter += 1
        stem = self.run_dir / ("%02d-%s" % (self.counter, label))
        args = [str(x) for x in args]
        print("+ " + shlex.join(args), flush=True)
        # Reuse the process's normal configured gh/git authentication. Do not
        # inspect credentials. Disable debug tracing and interactive setup.
        child_env = os.environ.copy()
        for key in ("GH_DEBUG", "DEBUG", "GIT_TRACE", "GIT_TRACE_CURL",
                    "GIT_CURL_VERBOSE", "GIT_TRACE_PACKET", "GIT_TRACE2",
                    "GIT_TRACE2_EVENT", "GIT_TRACE2_PERF"):
            child_env.pop(key, None)
        child_env["GH_PROMPT_DISABLED"] = "1"
        child_env["GIT_TERMINAL_PROMPT"] = "0"
        started = utc()
        proc = subprocess.Popen(
            args, cwd=str(cwd) if cwd else None,
            stdin=subprocess.PIPE if input_bytes is not None else subprocess.DEVNULL,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=child_env,
            start_new_session=True,
        )
        timed_out = False
        try:
            out, err = proc.communicate(input_bytes, timeout=timeout)
        except subprocess.TimeoutExpired:
            timed_out = True
            try:
                os.killpg(proc.pid, signal.SIGTERM)
            except ProcessLookupError:
                pass
            try:
                out, err = proc.communicate(timeout=5)
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                out, err = proc.communicate()
        code = 124 if timed_out else proc.returncode
        stem.with_suffix(".stdout").write_bytes(out)
        stem.with_suffix(".stderr").write_bytes(err)
        save_json(stem.with_suffix(".json"), {
            "started_at": started, "finished_at": utc(), "argv": args,
            "cwd": str(cwd) if cwd else None, "timeout_seconds": timeout,
            "returncode": code, "timed_out": timed_out,
        })
        if check and code != 0:
            raise Stop(label + " failed or timed out. See " + str(stem) +
                       ".*; no automatic retry.")
        return code, out, err

    def api(self, label, endpoint, fields=None, allow_404=False):
        args = ["gh", "api", "--hostname", "github.com", "--method", "GET",
                "--include", endpoint]
        for key, value in (fields or {}).items():
            args += ["--raw-field", key + "=" + str(value)]
        code, out, _ = self.run(label, args, timeout=60, check=False)
        normalized = out.replace(b"\r\n", b"\n")
        header, sep, raw = normalized.partition(b"\n\n")
        first = header.split(b"\n", 1)[0]
        match = re.fullmatch(rb"HTTP/\S+\s+(\d{3})(?:\s+.*)?", first)
        if not match or not sep:
            raise Stop(label + ": no authoritative HTTP/JSON response; stopping.")
        status = int(match.group(1))
        try:
            data = json.loads(raw)
        except (ValueError, UnicodeDecodeError):
            raise Stop(label + ": response was not complete JSON; stopping.")
        if status == 404 and allow_404 and code != 124:
            return None
        if status != 200 or code != 0:
            raise Stop(label + ": HTTP " + str(status) +
                       " or CLI failure; no automatic retry.")
        if data is None:
            raise Stop(label + ": HTTP 200 with JSON null is not a valid API response.")
        return data

    def git(self, label, *args, check=True, timeout=120, input_bytes=None):
        return self.run(label, ["git", "-C", self.worktree, *args],
                        check=check, timeout=timeout, input_bytes=input_bytes)

    def git_text(self, label, *args):
        return self.git(label, *args)[1].decode("utf-8").strip()

    def clone_canonical(self, url):
        # An existing fork head may be many commits behind main. A normal push
        # needs the full canonical ancestry even with a blob-filtered checkout.
        self.run("fresh-canonical-clone",
                 ["git", "clone", "--filter=blob:none", "--single-branch", "--no-tags",
                  "--branch", "main", "--origin", "upstream", "--no-checkout",
                  url, self.worktree], timeout=180)

    def read_ref(self, phase):
        result = self.api(phase + "-exact-ref",
                          "repos/" + FORK + "/git/ref/heads/" + BRANCH,
                          allow_404=True)
        return None if result is None else checked_ref(result)

    def exact_prs(self, phase):
        prs = self.api(phase + "-head-prs", "repos/" + UPSTREAM + "/pulls",
                       {"state": "all", "head": OWNER + ":" + BRANCH, "per_page": 100})
        if not isinstance(prs, list) or len(prs) >= 100:
            raise Stop("Exact-head PR listing is malformed or possibly truncated.")
        for pr in prs:
            head = pr.get("head") if isinstance(pr, dict) else None
            repo = head.get("repo") if isinstance(head, dict) else None
            if not isinstance(repo, dict) or repo.get("full_name") != FORK or head.get("ref") != BRANCH:
                raise Stop("Exact-head PR listing returned an unexpected head.")
        return prs

    def no_existing_pr(self, phase):
        prs = self.exact_prs(phase)
        if prs:
            raise Stop("Pre-existing exact-branch PR(s), in any state; reuse/review them: " +
                       ", ".join(str(pr.get("html_url") or "?") for pr in prs))
        queries = [
            ("id", "repo:" + UPSTREAM + " is:pr 474969"),
            ("title", 'repo:' + UPSTREAM + ' is:pr "' + TITLE + '"'),
        ]
        for label, query in queries:
            checked_search(self.api(
                phase + "-search-" + label, "search/issues",
                {"q": query, "per_page": 100},
            ))

    def canonical_ancestor(self, commit, fresh_base, label):
        if commit == fresh_base:
            return True
        code, _, _ = self.git(label, "merge-base", "--is-ancestor", commit, fresh_base,
                              check=False)
        if code not in (0, 1):
            raise Stop("Local canonical ancestry check failed or timed out.")
        return code == 0

    def check_proposal_entry(self, label, head):
        entry = self.git_text(label, "ls-tree", head, "--", PROPOSAL_PATH)
        if entry != "100644 blob " + PROPOSAL_BLOB + "\t" + PROPOSAL_PATH:
            raise Stop("Proposal tree entry must be the exact non-executable regular file.")

    def classify_existing_branch(self, expected, fresh_base, proposal_bytes):
        self.git("fetch-existing-branch", "fetch", "--depth=2", "--filter=blob:none",
                 "--no-tags", "fork",
                 REF + ":refs/remotes/fork/proposal")
        got = self.git_text("fetched-existing-head", "rev-parse",
                            "refs/remotes/fork/proposal")
        if got != expected:
            raise Stop("Branch moved since its initial read; do not overwrite it.")
        # The browser-created branch may still be exactly an older canonical
        # main commit. A fresh-main proposal is then a normal fast-forward.
        if self.canonical_ancestor(got, fresh_base, "clean-branch-base-ancestry"):
            return "clean_canonical_base", got
        parents = self.git_text("existing-parents", "show", "-s", "--format=%P", got).split()
        if len(parents) != 1 or not SHA_RE.fullmatch(parents[0]):
            raise Stop("Existing branch is neither a canonical base nor a single proposal commit.")
        parent = parents[0]
        checked_single_add(self.git_text(
            "existing-one-file-diff", "diff", "--name-status", "--no-renames", parent, got))
        self.check_proposal_entry("existing-proposal-tree-entry", got)
        actual = self.git("existing-proposal-bytes", "show", got + ":" + PROPOSAL_PATH)[1]
        if actual != proposal_bytes:
            raise Stop("Existing branch's proposal bytes differ; do not overwrite it.")
        if not self.canonical_ancestor(parent, fresh_base, "existing-proposal-base-ancestry"):
            raise Stop("Existing proposal commit is not based on verified canonical history.")
        return "matching_proposal", parent

    def execute(self, publish, reconcile_pr=False):
        proposal_bytes = (PACKAGE / "mo-474969.json").read_bytes()
        if sha256(proposal_bytes) != PROPOSAL_SHA256:
            raise Stop("Bundled proposal hash differs from the reviewed source.")
        proposal = json.loads(proposal_bytes)
        if proposal.get("id") != "mo-474969" or proposal.get("proposer", "").lower() != OWNER:
            raise Stop("Bundled proposal identity/proposer differs.")
        if not PR_BODY.is_file():
            raise Stop("Prepared PR body is missing.")
        body_bytes = PR_BODY.read_bytes()
        if sha256(body_bytes) != PR_BODY_SHA256:
            raise Stop("Prepared PR body differs from its reviewed bytes.")
        self.body_snapshot.write_bytes(body_bytes)
        for command in ("git", "gh"):
            if shutil.which(command) is None:
                raise Stop(command + " is unavailable; this script does not install tools.")
        self.current_stage = "initial reconciliation"
        login = self.run("authenticated-login",
                         ["gh", "api", "--hostname", "github.com", "user", "--jq", ".login"],
                         timeout=60)[1].decode().strip()
        if login.lower() != OWNER:
            raise Stop("Existing GitHub CLI identity is not " + OWNER + ".")
        if reconcile_pr:
            self.current_stage = "read-only existing PR reconciliation"
            prs = self.exact_prs("reconcile")
            if len(prs) != 1:
                raise Stop("Read-only reconciliation requires exactly one existing exact-head PR. "
                           "A zero count does not establish that an earlier creation failed.")
            head = self.read_ref("reconcile")
            if head is None:
                raise Stop("The existing PR head branch is absent.")
            self.clone_canonical("https://github.com/" + UPSTREAM + ".git")
            base = self.git_text("reconcile-canonical-main", "rev-parse", "refs/remotes/upstream/main")
            self.git("add-fork-remote", "remote", "add", "fork",
                     "https://github.com/" + FORK + ".git")
            kind, parent = self.classify_existing_branch(head, base, proposal_bytes)
            if kind != "matching_proposal":
                raise Stop("The existing PR head is not the exact one-commit proposal.")
            return self.verify_pr(prs[0], head, base, parent, body_bytes, create_exit=None)
        self.no_existing_pr("initial")
        remote_head = self.read_ref("initial")
        fork = self.api("fork-identity", "repos/" + FORK)
        if (not isinstance(fork, dict) or fork.get("full_name") != FORK or
            fork.get("fork") is not True or
            fork.get("parent", {}).get("full_name") != UPSTREAM or
            fork.get("permissions", {}).get("push") is not True):
            raise Stop("Fork identity, parent, or current push permission differs.")
        actions = self.api("fork-actions-readonly", "repos/" + FORK + "/actions/permissions")
        if not isinstance(actions, dict) or actions.get("enabled") is not False:
            raise Stop("Current FLEET_SETUP requires fork Actions disabled; not verified. "
                       "This script does not change repository permissions.")

        self.current_stage = "fresh canonical checkout and validation"
        self.clone_canonical("https://github.com/" + UPSTREAM + ".git")
        patterns = (
            "/tools/proposal_check.py\n/data/catalog.json\n/data/extra.json\n"
            "/data/extra2.json\n/data/extra3.json.gz\n/content/proposals/\n"
        ).encode()
        self.git("sparse-validation-inputs", "sparse-checkout", "set", "--no-cone", "--stdin",
                 input_bytes=patterns, timeout=180)
        self.git("canonical-detached-checkout", "checkout", "--detach",
                 "refs/remotes/upstream/main", timeout=180)
        base = self.git_text("canonical-base", "rev-parse", "HEAD")
        if not SHA_RE.fullmatch(base):
            raise Stop("Fresh canonical base SHA is malformed.")
        if self.git_text("clean-start", "status", "--porcelain", "--untracked-files=all"):
            raise Stop("Fresh isolated worktree is unexpectedly dirty.")
        occupied = self.git_text(
            "canonical-exact-paths", "ls-tree", "-r", "--name-only", base, "--",
            PROPOSAL_PATH, "statements/mo-474969.lean", "proofs/mo-474969.lean")
        if occupied:
            raise Stop("A target proposal/statement/proof is already on fresh canonical main: " +
                       occupied.replace("\n", ", "))
        self.git("add-fork-remote", "remote", "add", "fork",
                 "https://github.com/" + FORK + ".git")
        proposal_file = self.worktree / PROPOSAL_PATH
        proposal_file.parent.mkdir(parents=True, exist_ok=True)
        proposal_file.write_bytes(proposal_bytes)
        self.run("canonical-proposal-validator",
                 [sys.executable, "-I", "tools/proposal_check.py", PROPOSAL_PATH],
                 cwd=self.worktree, timeout=90)
        author_code = (
            "import json,runpy,sys;from pathlib import Path;"
            "n=runpy.run_path('tools/proposal_check.py');"
            "p=Path(sys.argv[1]);o=json.loads(p.read_text());"
            "k=n['known_catalogue'](skip_file=p.name);"
            "e=n['check'](o,p.name,author='tharunekam',known=k);"
            "print(json.dumps({'author':'tharunekam','errors':e}));"
            "sys.exit(1 if e else 0)"
        )
        self.run("canonical-author-validator",
                 [sys.executable, "-I", "-c", author_code, PROPOSAL_PATH],
                 cwd=self.worktree, timeout=90)
        self.git("stage-only-proposal", "add", "--", PROPOSAL_PATH)
        checked_single_add(self.git_text(
            "staged-one-file-diff", "diff", "--cached", "--name-status", "--no-renames"))
        staged_blob = self.git_text("staged-proposal-blob", "rev-parse", ":" + PROPOSAL_PATH)
        if staged_blob != PROPOSAL_BLOB:
            raise Stop("Git's staged bytes differ from the reviewed proposal.")
        if self.git_text("no-unstaged-changes", "diff", "--name-only"):
            raise Stop("Unexpected unstaged changes.")

        if remote_head is None:
            remote_kind, parent = "absent", base
        else:
            remote_kind, parent = self.classify_existing_branch(
                remote_head, base, proposal_bytes)
        needs_push = remote_kind != "matching_proposal"
        if needs_push:
            # This creates only the local branch in the new isolated checkout.
            # It never creates a second remote branch or chooses a different name.
            self.git("local-proposal-branch", "checkout", "-b", BRANCH)
            self.git("local-proposal-commit", "commit", "-m", TITLE)
            expected_head = self.git_text("local-head", "rev-parse", "HEAD")
            if self.git_text("local-parent", "rev-parse", "HEAD^") != base:
                raise Stop("New proposal commit is not based directly on fresh canonical main.")
            checked_single_add(self.git_text(
                "committed-one-file-diff", "diff", "--name-status",
                "--no-renames", base, expected_head))
            self.check_proposal_entry("committed-proposal-tree-entry", expected_head)
            if self.git_text("clean-committed-worktree", "status", "--porcelain",
                             "--untracked-files=all"):
                raise Stop("Commit left unexpected local changes; do not push.")
            parent = base
        else:
            expected_head = remote_head
        save_json(self.run_dir / "PREPARED.json", {
            "prepared_at": utc(), "canonical_base": base, "proposal_parent": parent,
            "head": expected_head, "remote_branch_state": remote_kind,
            "initial_remote_head": remote_head, "needs_normal_push": needs_push,
            "branch": BRANCH, "title": TITLE, "proposal_path": PROPOSAL_PATH,
            "proposal_sha256": PROPOSAL_SHA256, "proposal_git_blob": PROPOSAL_BLOB,
            "body_sha256": sha256(body_bytes),
            "worktree": str(self.worktree), "official_oma_verdict": None,
            "catalog_admitted": False,
        })
        if not publish:
            return {"status": "prepared_not_published", "head": expected_head,
                    "canonical_base": base, "remote_mutations": 0}

        self.current_stage = "last prewrite reconciliation"
        self.no_existing_pr("prewrite")
        current = self.read_ref("prewrite")
        if current != remote_head:
            raise Stop("Branch changed during preparation; no write is permitted.")
        if needs_push:
            self.current_stage = "normal fast-forward branch push"
            # No force option: Git rejects updates that would discard any
            # remote commit. The expected remote head was just reconciled.
            push_code, _, _ = self.git(
                "normal-proposal-push", "push", "--porcelain", "--no-follow-tags",
                "--recurse-submodules=no",
                "fork", expected_head + ":" + REF, check=False, timeout=120)
            actual = self.read_ref("after-push")
            if actual != expected_head:
                raise Stop("Push outcome was not reconciled to the exact expected head "
                           "(CLI exit " + str(push_code) + "). No retry or PR creation.")
        else:
            print("Reusing the verified matching branch without any ref write.", flush=True)

        self.current_stage = "PR creation"
        self.no_existing_pr("before-pr")
        if self.read_ref("before-pr") != expected_head:
            raise Stop("Branch changed before PR creation.")
        pr_code, _, _ = self.run(
            "create-pr",
            ["gh", "pr", "create", "--repo", "github.com/" + UPSTREAM, "--base", "main",
             "--head", OWNER + ":" + BRANCH, "--title", TITLE,
             "--body-file", self.body_snapshot],
            cwd=self.worktree, timeout=90, check=False)
        # Regardless of the CLI's return status, reconcile exactly once. Do not
        # send a second creation request when a first response is uncertain.
        prs = self.exact_prs("after-create")
        if len(prs) != 1:
            raise Stop("PR creation remains unconfirmed/ambiguous (CLI exit " +
                       str(pr_code) + "); no retry. Inspect saved readback.")
        return self.verify_pr(prs[0], expected_head, base, parent, body_bytes, create_exit=pr_code)

    def verify_pr(self, listing, expected_head, base, parent, body_bytes, create_exit):
        number = listing.get("number")
        if type(number) is not int or number <= 0:
            raise Stop("Malformed PR readback.")
        pr = self.api("final-pr-details", "repos/" + UPSTREAM + "/pulls/" + str(number))
        checked_pr(pr, expected_head)
        url = "https://github.com/" + UPSTREAM + "/pull/" + str(number)
        if pr.get("number") != number or pr.get("html_url") != url:
            raise Stop("Final PR number or URL differs from the canonical readback.")
        body = pr.get("body")
        if not isinstance(body, str) or body.strip() != body_bytes.decode("utf-8").strip():
            raise Stop("Final PR body differs from the prepared disclosure; no edit is attempted.")
        files = self.api("final-pr-files",
                         "repos/" + UPSTREAM + "/pulls/" + str(number) + "/files",
                         {"per_page": 100})
        if (not isinstance(files, list) or len(files) != 1 or
            not isinstance(files[0], dict) or files[0].get("filename") != PROPOSAL_PATH or
            files[0].get("status") != "added" or
            files[0].get("sha") != PROPOSAL_BLOB):
            raise Stop("Final PR file readback differs from the one reviewed proposal.")
        if self.read_ref("final") != expected_head:
            raise Stop("Final remote branch changed; no further mutation.")
        if create_exit is None:
            status = "existing_proposal_pr_readback_verified"
        elif create_exit == 0:
            status = "proposal_pr_created_and_readback_verified"
        else:
            status = "proposal_pr_readback_verified_after_uncertain_create"
        return {"status": status, "pr": number, "url": url, "head": expected_head,
                "canonical_base_used": parent, "canonical_main_observed": base,
                "proposal_sha256": PROPOSAL_SHA256, "create_cli_exit": create_exit,
                "catalog_admitted": None if create_exit is None else False, "official_oma_verdict": None,
                "merged": False,
                "next": "Track the independent proposal vote and minimum 48-hour gate. "
                        "Do not submit Lean proof bytes before admission."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--reconcile-pr", action="store_true",
                      help="verify an existing exact open PR using remote reads only")
    mode.add_argument("--publish", action="store_true",
                      help="perform the bounded normal push and PR creation")
    parser.add_argument("--work-root", type=Path,
                        help="parent for a new isolated run directory (default: system temp)")
    args = parser.parse_args()
    if args.work_root:
        args.work_root.mkdir(parents=True, exist_ok=True)
    run_dir = Path(tempfile.mkdtemp(
        prefix="mo474969-cli-", dir=str(args.work_root) if args.work_root else None)).resolve()
    runner = Runner(run_dir)
    print("Receipts and isolated worktree: " + str(run_dir), flush=True)
    try:
        result = runner.execute(args.publish, args.reconcile_pr)
        result["finished_at"] = utc()
        save_json(run_dir / "RESULT.json", result)
        print(json.dumps(result, indent=2), flush=True)
        return 0
    except (Stop, OSError, ValueError) as exc:
        result = {"status": "stopped", "at": utc(), "stage": runner.current_stage,
                  "reason": str(exc), "automatic_retry": False,
                  "instruction": "Keep this directory. Reconcile any uncertain remote "
                                 "write before considering another invocation."}
        save_json(run_dir / "RESULT.json", result)
        print(json.dumps(result, indent=2), file=sys.stderr, flush=True)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
