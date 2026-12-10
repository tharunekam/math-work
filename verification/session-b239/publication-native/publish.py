#!/usr/bin/env python3
"""Native metadata publication helper. Never edits proof sources or creates a PR."""
import argparse
import concurrent.futures
import datetime
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request

ALLOWED_BRANCHES = {
    "growth": "swarm/problem-Erdos1052.erdos_1052",
    "e601": "swarm/problem-Erdos601.erdos_601",
}
MATH_WORK_URLS = {
    "https://github.com/tharunekam/math-work",
    "https://github.com/tharunekam/math-work.git",
    "git@github.com:tharunekam/math-work.git",
}
SOURCE_URL = "https://github.com/tharunekam/open-math-agents.git"
CANONICAL_URL = "https://github.com/lefttosolve2/open-math-agents.git"
RESEARCH_REF = "refs/heads/research/w852-ordinal-quotients-and-intervals"
RESEARCH_SHA = "df01ae97c719bb50a537574cd864fbdf64811937"
HEAD = "64de28ebf57ee08756dce307bd98346ad2ce4722"
BASE = "2121a16b77048972ce4e09fdd425d14532a0b735"
FORK_BRANCH = "batch/erdos1052-growth-sess-20261209-2331-b239"
HEX = re.compile(r"^[0-9a-f]{40}$")
SHA256 = re.compile(r"^[0-9a-f]{64}$")

def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def digest(data):
    return hashlib.sha256(data).hexdigest()

def need(condition, message):
    if not condition:
        raise RuntimeError(message)

class GitError(RuntimeError):
    def __init__(self, args, code, stderr):
        super().__init__("git command failed (%d): %s\n%s" % (code, " ".join(args), stderr))
        self.stderr = stderr
        self.code = code

class Helper:
    def __init__(self, config_path):
        self.config_path = Path(config_path).resolve()
        self.c = json.loads(self.config_path.read_text())
        self.session = self.c["session"]
        need(self.session == "sess-20261209-2331-b239", "wrong session")
        self.packet = Path(self.c["packet_root"]).resolve()
        self.receipts = Path(self.c["receipt_dir"]).resolve()
        self.receipts.mkdir(parents=True, exist_ok=True)
        self.run_key = self.c.get("run_key") or (
            os.environ.get("GITHUB_RUN_ID", "manual") + "-" +
            os.environ.get("GITHUB_RUN_ATTEMPT", "1"))
        need(re.fullmatch(r"[A-Za-z0-9_-]+", self.run_key) is not None, "invalid run key")
        self.records = []
        self.observations = {}
        self.expected_packet = self.c.get("packet_commit") or os.environ.get("PACKET_COMMIT")
        need(bool(self.expected_packet and HEX.fullmatch(self.expected_packet)), "packet_commit required")
        need(self.git(self.packet, "rev-parse", "HEAD") == self.expected_packet, "wrong immutable packet")
        need(not self.git(self.packet, "status", "--porcelain", "--untracked-files=no"), "tracked packet files are modified")
        self.m = json.loads(self.packet_file(self.c["manifest"]).read_text())
        need(self.m["head"] == HEAD and self.m["base"] == BASE, "wrong candidate pins")
        need(self.m["intended_branch"] == FORK_BRANCH, "wrong publication branch")
        need(len(self.m["targets"]) == 4, "four source targets required")
        self.notice = self.c["growth_notice"]
        need("H2" in self.notice and "open" in self.notice.lower(), "growth notice must retain H2 OPEN")
        for key, branch in ALLOWED_BRANCHES.items():
            b = self.c["branches"][key]
            need(b["branch"] == branch, "unexpected shared branch")
            checkpoints = {"growth": "009af7810c726fc24d51bf3ffc729b8558d96671", "e601": "4b5f8efb07b8b4fb691dac3313110f533cd69986"}
            need(b.get("required_checkpoint") == checkpoints[key], "required shared checkpoint differs")
            need(b.get("remote", "origin") == "origin", "only origin is supported")
            for prefix in b["owned_prefixes"]:
                self.rel(prefix)
                if key == "growth":
                    need(prefix.startswith("verification/erdos1052/") and "session-b239" in PurePosixPath(prefix).parts[2:], "growth prefix must be inside its session-b239 verification directory")
                else:
                    need(prefix == "verification/erdos601/session-b239" or prefix.startswith("verification/erdos601/session-b239/"), "E601 prefix must be inside its session-b239 verification directory")
            self.rel(b["ledger"])
            need(b["ledger"] == "SWARM_STATE.md", "ledger must be exactly SWARM_STATE.md")
            need(not b["ledger"].startswith(("proofs/", "reductions/", ".github/")), "source ledger forbidden")
            self.rel(self.render(b["generated_prefix"], {}))
        self.limit = int(self.c.get("max_push_attempts", 4))
        need(1 <= self.limit <= 6, "push attempt limit must be 1..6")

    def render(self, text, values):
        values = dict(values, SESSION=self.session, RUN_KEY=self.run_key, HEAD=HEAD, BASE=BASE,
                      FORK_BRANCH=FORK_BRANCH)
        for key, value in values.items():
            text = text.replace("{{" + key + "}}", str(value))
        return text

    def rel(self, name):
        p = PurePosixPath(name)
        need(not p.is_absolute() and p.as_posix() == name and name not in ("", "."),
             "path must be normalized and relative")
        need(not any(x in ("..", ".git") for x in p.parts), "unsafe relative path")
        return name

    def packet_file(self, name):
        self.rel(name)
        p = self.packet / name
        need(p.is_file() and not p.is_symlink(), "missing/nonregular packet file")
        need(p.resolve().is_relative_to(self.packet), "packet path escapes checkout")
        return p

    def git(self, repo, *args, allow=False, raw=False, timeout=240):
        cmd = ["git", "-C", str(repo)] + list(args)
        env = dict(os.environ, GIT_TERMINAL_PROMPT="0", GIT_LITERAL_PATHSPECS="1")
        p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                           env=env, timeout=timeout)
        stderr = p.stderr.decode("utf-8", errors="replace")
        self.records.append({"at": now(), "argv": cmd, "exit": p.returncode,
                             "stdout_sha256": digest(p.stdout), "stderr": stderr})
        if p.returncode and not allow:
            raise GitError(list(args), p.returncode, stderr)
        if allow:
            return p.returncode, p.stdout, stderr
        return p.stdout if raw else p.stdout.decode("utf-8").strip()

    def save(self, name, record):
        name = self.rel(name)
        data = (json.dumps(record, indent=2, ensure_ascii=False) + "\n").encode()
        p = self.receipts / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(data)
        return p, data

    def emit(self, phase, result):
        result = dict(result, phase=phase, session=self.session, run_key=self.run_key,
                      finished_at=now(), native_commands=self.records, observations=self.observations)
        self.save(phase + ".json", result)
        print(json.dumps({"phase": phase, "result": result.get("result"),
                          "receipt": str(self.receipts / (phase + ".json"))}), flush=True)
        return result

    def owned(self, key, dest):
        self.rel(dest)
        b = self.c["branches"][key]
        need(any(dest == p or dest.startswith(p.rstrip("/") + "/")
                 for p in b["owned_prefixes"]), "destination outside owned metadata prefixes")
        need(not dest.startswith(("proofs/", "reductions/", ".github/")),
             "source/workflow mutation forbidden")
        return dest

    def safe_work_file(self, repo, dest):
        self.rel(dest)
        p = repo / dest
        need(p.resolve().is_relative_to(repo.resolve()), "work path escapes checkout")
        walk = repo
        for part in PurePosixPath(dest).parts:
            walk = walk / part
            need(not walk.is_symlink(), "symlink destination forbidden")
        return p

    def worktree(self, key):
        b = self.c["branches"][key]
        repo = Path(b["worktree"]).resolve()
        need(self.git(repo, "remote", "get-url", "origin") in MATH_WORK_URLS,
             "unexpected shared repository remote")
        need(self.git(repo, "symbolic-ref", "--short", "HEAD") == b["branch"],
             "checkout is detached or on wrong shared branch")
        need(not self.git(repo, "status", "--porcelain"), "shared worktree must be clean")
        return repo

    def event_text(self, event, values):
        need(event in self.c["ledger_text"], "missing ledger template: " + event)
        return self.render(self.c["ledger_text"][event], values).rstrip()

    def audit_ahead(self, repo, branch, fetched):
        key = next(k for k, v in ALLOWED_BRANCHES.items() if v == branch)
        anchor = self.c["branches"][key]["required_checkpoint"]
        code, _, _ = self.git(repo, "merge-base", "--is-ancestor", anchor, "HEAD", allow=True)
        for depth in (64, 128):
            if code == 0:
                break
            self.git(repo, "fetch", "--no-tags", "--depth=" + str(depth),
                     "--filter=blob:none", "origin", "refs/heads/" + branch)
            code, _, _ = self.git(repo, "merge-base", "--is-ancestor", anchor, "HEAD", allow=True)
        need(code == 0, "required shared checkpoint ancestry not established within depth128")
        need(self.git(repo, "merge-base", "--is-ancestor", fetched, "HEAD", allow=True)[0] == 0,
             "rebased HEAD is not descended from the fetched remote tip")
        ahead = self.git(repo, "rev-list", "--reverse", fetched + "..HEAD").splitlines()
        for commit in ahead:
            paths = self.git(repo, "diff-tree", "--no-commit-id", "--name-only", "-r", "-m", commit).splitlines()
            for path in paths:
                if path != "SWARM_STATE.md":
                    self.owned(key, path)
        self.observations.setdefault("shared_push_scope", []).append(
            {"branch": branch, "checkpoint": anchor, "fetched_tip": fetched,
             "head": self.git(repo, "rev-parse", "HEAD"), "ahead_commits": ahead,
             "scope": "ledger or this branch's owned metadata prefixes only"})

    def pull(self, repo, branch):
        gitdir = Path(self.git(repo, "rev-parse", "--absolute-git-dir"))
        need(not (gitdir / "rebase-merge").exists() and not (gitdir / "rebase-apply").exists(), "pre-existing rebase is not owned by this helper")
        try:
            self.git(repo, "pull", "--rebase", "origin", branch)
        except GitError:
            # Abort only a rebase started by this call; never resolve a peer conflict.
            if (Path(self.git(repo, "rev-parse", "--git-dir"))).is_absolute():
                gitdir = Path(self.git(repo, "rev-parse", "--git-dir"))
            else:
                gitdir = repo / self.git(repo, "rev-parse", "--git-dir")
            if (gitdir / "rebase-merge").exists() or (gitdir / "rebase-apply").exists():
                self.git(repo, "rebase", "--abort", allow=True)
            raise
        fetched = self.git(repo, "rev-parse", "FETCH_HEAD")
        self.audit_ahead(repo, branch, fetched)

    def archive(self, key, event, payloads, values):
        b = self.c["branches"][key]
        repo = self.worktree(key)
        branch = b["branch"]
        self.pull(repo, branch)
        marker = "<!-- native-publication:%s:%s:%s -->" % (self.session, self.run_key, event)
        ledger = self.safe_work_file(repo, b["ledger"])
        need(ledger.is_file(), "existing ledger required")
        old_ledger = ledger.read_bytes()
        text = self.event_text(event, values)
        if key == "growth":
            text += "\n\n" + self.notice
        expected = {}
        for dest, data, prior_sha in payloads:
            self.owned(key, dest)
            p = self.safe_work_file(repo, dest)
            if p.exists() and p.read_bytes() != data:
                need(prior_sha and digest(p.read_bytes()) == prior_sha,
                     "refusing to overwrite different owned evidence without expected prior SHA256")
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(data)
            expected[dest] = digest(data)
        if marker.encode() not in old_ledger:
            ledger.write_bytes(old_ledger + b"\n" + (marker + "\n" + text + "\n").encode())
        else:
            need(text.encode() in old_ledger, "existing event marker has different text")
        allowed = set(expected) | {b["ledger"]}
        changed = set(self.git(repo, "diff", "--name-only").splitlines())
        need(changed <= allowed, "unexpected worktree changes")
        self.git(repo, "add", "--", *sorted(allowed))
        rc, _, _ = self.git(repo, "diff", "--cached", "--quiet", allow=True)
        need(rc in (0, 1), "cannot inspect staged diff")
        if rc:
            identity = self.c["git_identity"]
            self.git(repo, "-c", "user.name=" + identity["name"],
                     "-c", "user.email=" + identity["email"], "commit", "-m",
                     "[problem-%s][%s] checkpoint: %s native metadata archive | remaining sorrys: 0 (scoped packet; root OPEN)" % ("Erdos1052" if key == "growth" else "Erdos601", self.session, event))
        pushes = []
        for attempt in range(1, self.limit + 1):
            # Required before EVERY push. Conflicts abort; only non-fast-forward
            # push races are retried. No reset, force push, or peer-file rewrite.
            self.pull(repo, branch)
            need(not self.git(repo, "status", "--porcelain"), "dirty worktree after rebase")
            for dest, sha in expected.items():
                need(digest(self.git(repo, "show", "HEAD:" + dest, raw=True)) == sha,
                     "rebased evidence differs")
            need(marker.encode() in self.git(repo, "show", "HEAD:" + b["ledger"], raw=True),
                 "rebased ledger event missing")
            pushed = self.git(repo, "rev-parse", "HEAD")
            code, _, error = self.git(repo, "push", "origin", "HEAD:refs/heads/" + branch, allow=True)
            pushes.append({"attempt": attempt, "head": pushed, "exit": code, "stderr": error})
            if code:
                race = ("[rejected]" in error and
                        any(s in error for s in ("non-fast-forward", "fetch first")))
                need(race and attempt < self.limit, "push failed; not a retryable CAS race")
                continue
            self.git(repo, "fetch", "--no-tags", "--depth=1", "origin", "refs/heads/" + branch)
            readback = self.git(repo, "rev-parse", "FETCH_HEAD")
            for dest, sha in expected.items():
                need(digest(self.git(repo, "show", readback + ":" + dest, raw=True)) == sha,
                     "remote readback evidence differs")
            need(marker.encode() in self.git(repo, "show", readback + ":" + b["ledger"], raw=True),
                 "remote readback ledger event missing")
            return {"branch": branch, "pushed_head": pushed, "readback_head": readback,
                    "same_tip": readback == pushed, "owned_payload_verified": True,
                    "marker": marker, "files": expected, "pushes": pushes, "at": now()}
        raise RuntimeError("push attempt limit exhausted")

    def configured_payloads(self, key):
        payloads = []
        for row in self.c["branches"][key].get("files", []):
            data = self.packet_file(row["source"]).read_bytes()
            if row.get("sha256"):
                need(digest(data) == row["sha256"], "packet file digest mismatch")
            payloads.append((self.render(row["destination"], {}), data, row.get("expected_old_sha256")))
        return payloads

    def generated_payload(self, key, name, record):
        prefix = self.render(self.c["branches"][key]["generated_prefix"], {})
        dest = self.owned(key, prefix.rstrip("/") + "/" + name + ".json")
        data = (json.dumps(record, indent=2, ensure_ascii=False) + "\n").encode()
        self.save(name + ".json", record)
        return dest, data, None

    def ls_remote(self, repo, url, ref, timeout=35):
        lines = self.git(repo, "ls-remote", url, ref, timeout=timeout).splitlines()
        need(len(lines) <= 1, "ambiguous remote ref")
        if not lines:
            return None
        sha, actual = lines[0].split()
        need(actual == ref and HEX.fullmatch(sha), "malformed remote ref")
        return sha

    def init_repo(self, root, name, url):
        p = root / name
        p.mkdir()
        self.git(p, "init", "--quiet")
        self.git(p, "remote", "add", "origin", url)
        return p

    def fetch(self, repo, *refs):
        self.git(repo, "-c", "protocol.version=2", "fetch", "--quiet", "--no-tags",
                 "--depth=1", "--filter=blob:none", "origin", *refs)

    def source_chain(self, repo, branch_ref=None):
        refs = [BASE] + [r["commit"] for r in self.m["targets"]]
        if branch_ref:
            self.fetch(repo, branch_ref)
            need(self.git(repo, "rev-parse", "FETCH_HEAD") == HEAD, "fetched fork branch has wrong head")
        self.fetch(repo, *refs)
        chain, expected = [], []
        parent = BASE
        for row in self.m["targets"]:
            need(row["parent"] == parent, "manifest parent chain broken")
            raw = self.git(repo, "cat-file", "commit", row["commit"])
            parents = [l[7:] for l in raw.split("\n\n", 1)[0].splitlines()
                       if l.startswith("parent ")]
            need(parents == [parent], "source commit parent mismatch")
            need(self.git(repo, "diff", "--name-status", parent, row["commit"]) ==
                 "A\t" + row["path"], "source commit is not its exact single addition")
            blob = self.git(repo, "rev-parse", row["commit"] + ":" + row["path"])
            data = self.git(repo, "show", row["commit"] + ":" + row["path"], raw=True)
            need(blob == row["expected_git_blob"] and digest(data) == row["expected_sha256"],
                 "source blob or SHA256 mismatch")
            chain.append({"commit": row["commit"], "parent": parent, "path": row["path"],
                          "blob": blob, "sha256": digest(data), "bytes": len(data)})
            expected.append("A\t" + row["path"])
            parent = row["commit"]
        need(parent == HEAD, "source chain does not end at head")
        need(sorted(self.git(repo, "diff", "--name-status", BASE, HEAD).splitlines()) ==
             sorted(expected), "candidate diff is not exactly four additions")
        need(self.git(repo, "rev-parse", HEAD + "^{tree}") == self.m["tree"], "candidate tree mismatch")
        if branch_ref:
            need(self.ls_remote(repo, SOURCE_URL, branch_ref) == HEAD, "fork branch changed during native checks")
        return {"head": HEAD, "base": BASE, "tree": self.m["tree"], "files": chain}

    def http_json(self, url, authenticated=False, timeout=35):
        headers = {"User-Agent": "Mozilla/5.0", "Accept": "application/json"}
        if authenticated:
            token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
            if token:
                headers["Authorization"] = "Bearer " + token
        started = now()
        req = urllib.request.Request(url, headers=headers)
        with urllib.request.urlopen(req, timeout=timeout) as response:
            raw = response.read(4000001)
            need(len(raw) <= 4000000, "oversized HTTP response")
            need(response.status == 200, "HTTP status is not 200")
            return {"url": url, "requested_at": started, "observed_at": now(),
                    "http_status": response.status, "http_date": response.headers.get("date"),
                    "body_sha256": digest(raw), "body": json.loads(raw)}

    def priority(self):
        params = urllib.parse.urlencode({"view": "earliest",
                   "paths": ",".join(r["path"] for r in self.m["targets"])})
        urls = {"pending": "https://lefttosolve.com/api/pending?" + params + "&by=tharunekam",
                "queue": "https://lefttosolve.com/api/queue?" + params}
        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
            jobs = {k: pool.submit(self.http_json, u) for k, u in urls.items()}
            rows = {k: f.result() for k, f in jobs.items()}
        for key, row in rows.items():
            body = row["body"]
            need(isinstance(body, dict) and isinstance(body.get("earliest"), dict),
                 "invalid priority-view schema")
            need(not body["earliest"], "priority conflict in " + key)
            if key == "queue":
                need(body.get("enabled") is True and body.get("live") is True,
                     "queue is disabled or not live")
            else:
                need(isinstance(body.get("asOf"), str), "pending asOf missing")
        return rows

    def dedup(self):
        expected = {
            "batch/erdos1052-growth-sess-20261209-2331-b239",
            "batch/erdos1052-smooth-odd-sess-20261209-0315-6070",
            "batch/erdos1052-growing-support-sess-20261209-0315-6070",
        }
        heads = self.m["dedup_heads"]
        need(len(heads) == 3 and {h["branch"] for h in heads} == expected and
             all(h["owner"] == "tharunekam" for h in heads), "dedup head manifest differs")
        records = []
        self.observations["dedup"] = records
        for head in heads:
            query = urllib.parse.urlencode({"state": "all",
                "head": head["owner"] + ":" + head["branch"], "per_page": 100})
            response = self.http_json("https://api.github.com/repos/lefttosolve2/open-math-agents/pulls?" + query, authenticated=True)
            rows = response["body"]
            need(isinstance(rows, list), "dedup collection is not a list")
            record = {"head": head, "url": response["url"], "observed_at": response["observed_at"],
                      "count": len(rows), "prs": []}
            records.append(record)
            for pr in rows[:5]:
                detail = {"number": pr["number"], "state": pr["state"],
                          "head": pr["head"]["sha"], "url": pr["html_url"]}
                record["prs"].append(detail)
                files_url = "https://api.github.com/repos/lefttosolve2/open-math-agents/pulls/" + str(pr["number"]) + "/files?per_page=100"
                detail["files"] = self.http_json(files_url, authenticated=True)["body"]
            need(not rows, "existing all-state PR requires reconciliation before publication")
        return records

    def canonical_paths(self, repo):
        self.fetch(repo, "refs/heads/main")
        pin = self.git(repo, "rev-parse", "FETCH_HEAD")
        absent = [r["path"] for r in self.m["targets"]] + self.m["ancestor_proof_paths_must_be_absent"]
        same = dict(self.m["existing_ancestor_reductions_must_match"])
        same.update(self.m["trusted_tool_blobs_must_match"])
        same.update(self.m["catalog_blob_must_match"])
        found = {}
        for line in self.git(repo, "ls-tree", pin, "--", *(absent + list(same))).splitlines():
            meta, path = line.split("\t", 1)
            mode, typ, sha = meta.split()
            found[path] = {"mode": mode, "type": typ, "sha": sha}
        need(all(p not in found for p in absent), "target or ancestor proof already canonical")
        need(all(p in found and found[p]["type"] == "blob" and found[p]["sha"] == sha
                 for p, sha in same.items()), "ancestor/tool/catalog changed")
        return {"canonical": pin, "checked_at": now(), "absent_paths": absent,
                "unchanged": {p: found[p] for p in same}}

    def phase_archive(self):
        research_repo = self.worktree("e601")
        observed = self.ls_remote(research_repo, "https://github.com/tharunekam/math-work.git", RESEARCH_REF)
        need(observed == RESEARCH_SHA, "E601 research ref differs from authenticated candidate")
        ref_record = {"research_ref": RESEARCH_REF, "expected": RESEARCH_SHA, "observed": observed, "at": now()}
        e_payloads = self.configured_payloads("e601") + [self.generated_payload("e601", "e601-source-ref", ref_record)]
        e = self.archive("e601", "e601_complete", e_payloads, {"SOURCE_HEAD": RESEARCH_SHA})
        g = self.archive("growth", "growth_publishing", self.configured_payloads("growth"), {})
        return self.emit("archive", {"result": "ARCHIVED_WITH_NATIVE_READBACK", "e601": e, "growth": g})

    def phase_preflight(self):
        attempts = []
        with tempfile.TemporaryDirectory(prefix="publication-preflight-") as tmp:
            root = Path(tmp)
            source = self.init_repo(root, "source", SOURCE_URL)
            canonical = self.init_repo(root, "canonical", CANONICAL_URL)
            chain = self.source_chain(source)
            for _ in range(3):
                record = self.canonical_paths(canonical)
                record["dedup"] = self.dedup()
                record["priority"] = self.priority()
                record["main_readback"] = self.ls_remote(canonical, CANONICAL_URL, "refs/heads/main")
                attempts.append(record)
                if record["main_readback"] == record["canonical"]:
                    break
            need(attempts[-1]["main_readback"] == attempts[-1]["canonical"],
                 "canonical main continued moving; fresh preflight required")
        report = {"result": "PASSED_NATIVE_PREFLIGHT", "session": self.session, "at": now(),
                  "source": chain, "attempts": attempts,
                  "priority_scope": "Exact public paths only; pending asOf retained; not a signed full-feed inventory."}
        payload = self.generated_payload("growth", "growth-native-preflight", report)
        archived = self.archive("growth", "growth_preflight", [payload],
                                {"CANONICAL": attempts[-1]["canonical"], "REPORT_PATH": payload[0]})
        return self.emit("preflight", {"result": "PASSED_NATIVE_PREFLIGHT",
                         "report": report, "archive": archived})

    def timeout_release(self, phase, handoff):
        report = {"result": "READY_FOR_PUBLISH_TIMEOUT", "phase": phase, "head": HEAD,
                  "branch": FORK_BRANCH, "handoff": handoff, "at": now()}
        payload = self.generated_payload("growth", phase + "-timeout", report)
        archived = self.archive("growth", "growth_timeout_" + phase, [payload], {"HANDOFF": handoff})
        self.emit(phase, {"result": report["result"], "report": report, "archive": archived})
        return 3

    def prior_phase(self, phase, expected_result):
        path = self.receipts / (phase + ".json")
        need(path.is_file(), "required prior phase receipt is missing: " + phase)
        report = json.loads(path.read_text())
        need(report.get("session") == self.session and report.get("run_key") == self.run_key and report.get("result") == expected_result, "prior phase receipt does not match this run")

    def phase_wait_branch(self):
        self.prior_phase("preflight", "PASSED_NATIVE_PREFLIGHT")
        deadline = time.monotonic() + min(1200, int(self.c.get("branch_wait_seconds", 1200)))
        ref = "refs/heads/" + FORK_BRANCH
        with tempfile.TemporaryDirectory(prefix="publication-branch-") as tmp:
            repo = self.init_repo(Path(tmp), "fork", SOURCE_URL)
            while True:
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    return self.timeout_release("branch", "Inspect " + ref + "; create only if absent at " + HEAD + ". Refresh canonical/priority checks, then native-refetch and publish exactly once.")
                actual = self.ls_remote(repo, SOURCE_URL, ref, timeout=min(35, remaining))
                if actual:
                    need(actual == HEAD, "existing fork branch has unexpected head")
                    report = self.source_chain(repo, ref)
                    report.update(result="FORK_BRANCH_NATIVE_VERIFIED", ref=ref, at=now())
                    payload = self.generated_payload("growth", "growth-native-fork-branch", report)
                    archived = self.archive("growth", "growth_branch_verified", [payload], {})
                    self.emit("wait-branch", {"result": report["result"], "report": report, "archive": archived})
                    return 0
                if time.monotonic() >= deadline:
                    return self.timeout_release("branch",
                        "Create exactly " + ref + " at " + HEAD +
                        " only after refreshed canonical/priority checks; then native-refetch and publish the four-file packet.")
                time.sleep(min(5, max(0, deadline - time.monotonic())))

    def phase_wait_pr(self):
        self.prior_phase("wait-branch", "FORK_BRANCH_NATIVE_VERIFIED")
        query = urllib.parse.urlencode({"state": "all", "head": "tharunekam:" + FORK_BRANCH, "per_page": 100})
        url = "https://api.github.com/repos/lefttosolve2/open-math-agents/pulls?" + query
        deadline = time.monotonic() + min(600, int(self.c.get("pr_wait_seconds", 600)))
        polls = []
        while True:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                return self.timeout_release("pr", "Inspect the all-state PR collection for " + FORK_BRANCH + " at " + HEAD + "; refresh priority, publish only if absent, and verify exactly four files/four commits.")
            response = self.http_json(url, authenticated=True, timeout=min(35, remaining))
            rows = response["body"]
            need(isinstance(rows, list), "PR collection is not a list")
            polls.append({"at": response["observed_at"], "count": len(rows)})
            if rows:
                need(len(rows) == 1, "duplicate all-state PRs for intended branch")
                item = rows[0]
                number = item["number"]
                base = "https://api.github.com/repos/lefttosolve2/open-math-agents/pulls/" + str(number)
                pr_readback = self.http_json(base, authenticated=True)
                pr = pr_readback["body"]
                need(pr.get("state") == "open" and pr.get("merged") is False and pr.get("draft") is False, "PR is not open and non-draft")
                need(pr.get("user", {}).get("login") == "tharunekam", "unexpected PR author")
                for text in self.c.get("required_pr_body_substrings", ["H2", "open"]):
                    need(text.casefold() in (pr.get("body") or "").casefold(), "PR body is missing required credit/open-limit text")
                need(pr["head"]["sha"] == HEAD and pr["head"]["ref"] == FORK_BRANCH and
                     pr["head"]["repo"]["full_name"] == "tharunekam/open-math-agents", "wrong PR source")
                need(pr["base"]["repo"]["full_name"] == "lefttosolve2/open-math-agents" and
                     pr["base"]["ref"] == "main", "wrong PR base")
                need(pr.get("changed_files") == 4 and pr.get("commits") == 4, "wrong PR scope")
                files = self.http_json(base + "/files?per_page=100", authenticated=True)["body"]
                commits = self.http_json(base + "/commits?per_page=100", authenticated=True)["body"]
                expected = {r["path"]: r["expected_git_blob"] for r in self.m["targets"]}
                need(isinstance(files, list) and len(files) == 4 and
                     {f["filename"] for f in files} == set(expected), "PR file set differs")
                need(all(f["status"] == "added" and f["deletions"] == 0 and
                         f["sha"] == expected[f["filename"]] for f in files), "PR additions differ")
                need([x["sha"] for x in commits] == [r["commit"] for r in self.m["targets"]],
                     "PR commit chain differs")
                for row, commit in zip(self.m["targets"], commits):
                    need([p["sha"] for p in commit["parents"]] == [row["parent"]], "PR parent differs")
                with tempfile.TemporaryDirectory(prefix="publication-pr-ref-") as tmp:
                    repo = self.init_repo(Path(tmp), "fork", SOURCE_URL)
                    need(self.ls_remote(repo, SOURCE_URL, "refs/heads/" + FORK_BRANCH) == HEAD,
                         "fork ref changed after PR check")
                report = {"result": "SUBMITTED", "pr_number": number, "pr_url": pr["html_url"],
                          "head": HEAD, "title": pr["title"], "body": pr.get("body"),
                          "pr_readback": pr_readback, "files": files, "commits": commits, "polls": polls, "at": now()}
                payload = self.generated_payload("growth", "growth-submitted", report)
                archived = self.archive("growth", "growth_submitted", [payload],
                                        {"PR_NUMBER": number, "PR_URL": pr["html_url"]})
                self.emit("wait-pr", {"result": "SUBMITTED_RELEASED", "report": report, "archive": archived})
                return 0
            if time.monotonic() >= deadline:
                return self.timeout_release("pr",
                    "Fork branch is " + FORK_BRANCH + " at " + HEAD +
                    "; no PR was observed by this helper. Refresh priority and all-state dedup, publish once, and native/API-readback the exact four-file packet.")
            time.sleep(min(30, max(0, deadline - time.monotonic())))

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--config", required=True)
    parser.add_argument("phase", choices=["archive", "preflight", "wait-branch", "wait-pr"])
    args = parser.parse_args()
    helper = None
    try:
        helper = Helper(args.config)
        if args.phase == "archive":
            helper.phase_archive()
        elif args.phase == "preflight":
            helper.phase_preflight()
        elif args.phase == "wait-branch":
            return helper.phase_wait_branch()
        else:
            return helper.phase_wait_pr()
        return 0
    except Exception as error:
        record = {"result": "ERROR_NO_PUBLICATION_CLEARANCE", "phase": args.phase,
                  "error_type": type(error).__name__, "error": str(error), "at": now()}
        if helper:
            if "growth_error" in helper.c["ledger_text"]:
                try:
                    blocked = dict(record, session=helper.session, accepted_head=HEAD,
                                   publication_state="AWAITING_CURRENT_PREFLIGHT", at=now())
                    payload = helper.generated_payload("growth", "growth-preflight-blocked", blocked)
                    record["failure_archive"] = helper.archive("growth", "growth_error", [payload], {"HANDOFF": "Phase " + args.phase + " failed: " + str(error)[:2000]})
                except Exception as release_error:
                    record["failure_archive_error"] = str(release_error)
            helper.emit(args.phase, record)
        else:
            print(json.dumps(record), flush=True)
        return 1

if __name__ == "__main__":
    sys.exit(main())
