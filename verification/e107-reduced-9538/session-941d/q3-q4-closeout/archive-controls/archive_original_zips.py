#!/usr/bin/env python3
"""Preserve two exact original E107 quadrant ZIPs; archive bytes only, no proof execution.

Default is read-only. --publish permits only the fixed three-path destination set
through an expected-head nonforced GraphQL CAS after a clean native pull/rebase.
It neither extracts nor executes an archive member and makes no proof verdict.
"""
from __future__ import annotations
import argparse
import base64
import hashlib
import http.client
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request

sys.dont_write_bytecode = True
REPOSITORY = "tharunekam/math-work"
REPOSITORY_ID = 1481102258
BRANCH = "swarm/problem-Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2"
SESSION = "sess-20261214-0559-941d"
EVENT_SHA = "ad064088657c28d46f0da34c2c7c0329ebebd33f"
SOURCE_COMMIT = "b698deaa4f2165a7b72285a482a0dd4889e46253"
CLAIM_COMMIT = "1c621a76766ac18ac96854f276e3cc44b2f7e20d"
TARGET = "verification/e107-reduced-9538/session-941d/q3-q4-closeout"
RECEIPT = TARGET + "/archive/ARCHIVED.json"
REF = "refs/heads/" + BRANCH
REMOTE = "https://github.com/" + REPOSITORY + ".git"
API_ROOT = "https://api.github.com"
ARTIFACTS = json.loads("[{\"quadrant\":3,\"id\":16738403376,\"name\":\"e107-quadrant3-source-clean-5a57-49249730179-1\",\"size\":24845669,\"sha256\":\"e1b8b935ae3753322acffe9c75e8ce0c3656f62a2ea28db18c60482e5c42c6e2\",\"git_blob\":\"2815af300aade1f4d1ab7eb98e1e442a37da36c0\",\"run_id\":49249730179,\"job_id\":151516470955,\"workflow_path\":\".github/workflows/e107-quadrant3-5a57.yml\",\"destination\":\"verification/e107-reduced-9538/session-941d/q3-q4-closeout/quadrant3/original-artifact.zip\"},{\"quadrant\":4,\"id\":16736304378,\"name\":\"e107-quadrant4-source-clean-5a57-49249730109-1\",\"size\":17720637,\"sha256\":\"093ef2f3629f5738b8b05d4afd8036b03c389ffd2c625041397a66d26e842503\",\"git_blob\":\"5409101bd697ac8b35b0ed7e00da2f8d63529ac8\",\"run_id\":49249730109,\"job_id\":151516469909,\"workflow_path\":\".github/workflows/e107-quadrant4-5a57.yml\",\"destination\":\"verification/e107-reduced-9538/session-941d/q3-q4-closeout/quadrant4/original-artifact.zip\"}]")
ZIP_PATHS = {s["id"]: s["destination"] for s in ARTIFACTS}
ALLOWED_PATHS = frozenset(ZIP_PATHS.values()) | {RECEIPT}
JSON_LIMIT = 2_000_000
MAX_ATTEMPTS = 12
MESSAGE = ("[problem-Erdos107.erdos_107][" + SESSION + "] checkpoint: preserve exact original Q3 Q4 ZIPs"
           " | remaining sorrys: 0; proof authentication recorded separately")
class GateError(RuntimeError):
    pass
def require(ok, message):
    if not ok:
        raise GateError(message)
def sha(data):
    return hashlib.sha256(data).hexdigest()
def binding(data):
    return {"bytes": len(data), "sha256": sha(data),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}
def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
def unique_pairs(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result
def json_read(raw):
    try:
        return json.loads(raw, object_pairs_hook=unique_pairs)
    except (ValueError, UnicodeError) as error:
        raise GateError("invalid JSON bytes") from error

class RemoteError(GateError):
    pass


class Collision(GateError):
    pass


def oid(value):
    require(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value),
            "invalid Git object ID")
    return value


def safe_storage_url(url):
    p = urllib.parse.urlsplit(url)
    host = (p.hostname or "").lower()
    try:
        port_ok = p.port in (None, 443)
    except ValueError:
        port_ok = False
    suffixes = (".blob.core.windows.net", ".actions.githubusercontent.com",
                ".githubusercontent.com", ".s3.amazonaws.com")
    require(p.scheme == "https" and port_ok and not p.username and not p.password
            and not p.fragment and not any(c in url for c in "\r\n")
            and (host == "github.com" or any(host.endswith(s) for s in suffixes)),
            "artifact redirect is outside approved HTTPS storage")
    return url


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class Transport:
    def __init__(self):
        self.opener = urllib.request.build_opener(NoRedirect())

    def request(self, method, url, *, body=None, token=None, limit=JSON_LIMIT,
                accept="application/vnd.github+json"):
        headers = {"Accept": accept, "User-Agent": "E107Q3Q4Archive941d"}
        parsed = urllib.parse.urlsplit(url)
        if parsed.netloc == "api.github.com":
            headers["X-GitHub-Api-Version"] = "2022-11-28"
        if token is not None:
            require(parsed.scheme == "https" and parsed.netloc == "api.github.com",
                    "refusing authenticated request outside the GitHub API")
            headers["Authorization"] = "Bearer " + token
        if body is not None:
            headers["Content-Type"] = "application/json"
        req = urllib.request.Request(url, data=body, headers=headers, method=method)
        try:
            response = self.opener.open(req, timeout=60)
        except urllib.error.HTTPError as error:
            response = error
        except (urllib.error.URLError, TimeoutError, OSError, http.client.HTTPException):
            raise RemoteError("HTTP transport failed before response") from None
        try:
            with response:
                status, response_headers = response.status, dict(response.headers)
                data = response.read(limit + 1)
        except (TimeoutError, OSError, http.client.HTTPException):
            raise RemoteError("HTTP response read failed") from None
        require(len(data) <= limit, "HTTP response exceeded exact byte bound")
        return status, response_headers, data


class GitHub:
    def __init__(self, token, transport=None):
        self._token = token
        self.transport = transport or Transport()
        self.node_id = None

    def api(self, method, path, value=None, expected=(200,)):
        require(path.startswith("/") and not path.startswith("//"), "invalid API path")
        body = None if value is None else json.dumps(value).encode()
        status, _, raw = self.transport.request(
            method, API_ROOT + path, body=body, token=self._token)
        if status not in expected:
            raise RemoteError("GitHub API returned HTTP " + str(status))
        try:
            result = json_read(raw)
        except GateError:
            raise RemoteError("GitHub API returned invalid JSON") from None
        require(isinstance(result, dict), "GitHub API result must be an object")
        return result

    def validate_repository(self):
        q = self.api("GET", "/repos/" + REPOSITORY)
        require(q["id"] == REPOSITORY_ID and q["full_name"] == REPOSITORY
                and q["private"] is False and isinstance(q.get("node_id"), str),
                "repository identity/public-read mismatch")
        self.node_id = q["node_id"]

    def ref_head(self):
        q = self.api("GET", "/repos/" + REPOSITORY + "/git/ref/heads/" + BRANCH)
        require(q["ref"] == REF and q["object"]["type"] == "commit", "target ref mismatch")
        return oid(q["object"]["sha"])

    def context(self, spec):
        base = "/repos/" + REPOSITORY + "/actions/runs/" + str(spec["run_id"])
        run = self.api("GET", base + "/attempts/1")
        jobs = self.api("GET", base + "/attempts/1/jobs?per_page=100")
        require(run["id"] == spec["run_id"] and run["run_attempt"] == 1
                and run["head_sha"] == EVENT_SHA and run["head_branch"] == BRANCH
                and run["path"] == spec["workflow_path"]
                and run["status"] == "completed" and run["conclusion"] == "success"
                and run["event"] == "push" and run["repository"]["id"] == REPOSITORY_ID
                and run["head_repository"]["id"] == REPOSITORY_ID,
                "original terminal run identity differs")
        require(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1,
                "original job inventory differs")
        job = jobs["jobs"][0]
        require(job["id"] == spec["job_id"] and job["run_id"] == spec["run_id"]
                and job["status"] == "completed" and job["conclusion"] == "success"
                and job["steps"] and all(s["status"] == "completed" and s["conclusion"] == "success"
                                        for s in job["steps"]),
                "original terminal job or step differs")
        return {"run": run, "jobs": jobs}

    def download(self, spec):
        base = "/repos/" + REPOSITORY + "/actions/artifacts/" + str(spec["id"])
        meta = self.api("GET", base)
        require(meta["id"] == spec["id"] and meta["name"] == spec["name"]
                and meta["size_in_bytes"] == spec["size"]
                and meta["digest"] == "sha256:" + spec["sha256"] and meta["expired"] is False,
                "proof artifact API metadata mismatch")
        run = meta["workflow_run"]
        require(run["id"] == spec["run_id"] and run["head_sha"] == EVENT_SHA
                and run["repository_id"] == REPOSITORY_ID and run["head_repository_id"] == REPOSITORY_ID,
                "proof artifact source/run mismatch")
        status, headers, data = self.transport.request(
            "GET", API_ROOT + base + "/zip", token=self._token, limit=spec["size"])
        for hop in range(6):
            if status == 200:
                require(len(data) == spec["size"] and sha(data) == spec["sha256"],
                        "proof artifact ZIP digest mismatch")
                return data
            require(hop < 5 and status in (301, 302, 303, 307, 308),
                    "proof artifact download returned HTTP " + str(status))
            url = next((v for k, v in headers.items() if k.lower() == "location"), None)
            require(isinstance(url, str), "artifact redirect has no location")
            # Authorization is deliberately absent on every storage request.
            status, headers, data = self.transport.request(
                "GET", safe_storage_url(url), token=None, limit=spec["size"],
                accept="application/octet-stream")
        raise GateError("artifact redirect limit exceeded")

    def blob(self, data):
        q = self.api("POST", "/repos/" + REPOSITORY + "/git/blobs",
                     {"encoding": "base64", "content": base64.b64encode(data).decode("ascii")},
                     expected=(201,))
        value = oid(q["sha"])
        require(value == binding(data)["git_blob"], "created blob identity mismatch")
        return value

    def tree(self, base_tree, entries):
        require(set(entries) <= ALLOWED_PATHS, "tree edit escaped the exact gate whitelist")
        q = self.api("POST", "/repos/" + REPOSITORY + "/git/trees", {
            "base_tree": oid(base_tree),
            "tree": [{"path": p, "mode": "100644", "type": "blob", "sha": oid(s)}
                     for p, s in sorted(entries.items())],
        }, expected=(201,))
        return oid(q["sha"])

    def commit(self, parent, tree):
        q = self.api("POST", "/repos/" + REPOSITORY + "/git/commits", {
            "message": MESSAGE, "tree": oid(tree), "parents": [oid(parent)],
        }, expected=(201,))
        require([p["sha"] for p in q["parents"]] == [parent] and q["tree"]["sha"] == tree,
                "created commit binding mismatch")
        return oid(q["sha"])

    def cas(self, before, after):
        require(self.node_id is not None, "repository not validated")
        q = self.api("POST", "/graphql", {
            "query": ("mutation($input: UpdateRefsInput!) { "
                      "updateRefs(input: $input) { clientMutationId } }"),
            "variables": {"input": {
                "repositoryId": self.node_id,
                "clientMutationId": SESSION + "-q3-q4-archive-" + before[:12],
                "refUpdates": [{"name": REF, "beforeOid": oid(before),
                                "afterOid": oid(after), "force": False}],
            }},
        })
        if q.get("errors"):
            raise RemoteError("GitHub GraphQL rejected the beforeOid update")
        require(isinstance(q.get("data"), dict) and q["data"].get("updateRefs") is not None,
                "GitHub returned no ref update result")


class GitMirror:
    """Public native clone/pull for reads; API credentials never enter Git."""

    def __init__(self, directory):
        self.directory = Path(directory)
        require(not self.directory.exists(), "mirror destination already exists")
        self._run(["clone", "--filter=blob:none", "--no-checkout", "--depth=1",
                   "--no-tags", "--single-branch", "--branch", BRANCH, REMOTE,
                   str(self.directory)], cwd=None)
        self.git("sparse-checkout", "init", "--cone")
        self.git("sparse-checkout", "set", TARGET)
        self.git("checkout", "--quiet", BRANCH)

    def _run(self, args, cwd):
        env = {k: v for k, v in os.environ.items()
               if k not in ("GH_TOKEN", "GITHUB_TOKEN", "SSH_ASKPASS") and not k.startswith("GIT_")}
        env.update(GIT_TERMINAL_PROMPT="0", GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)
        cmd = ["git", "-c", "credential.helper=", "-c", "core.askPass=",
               "-c", "http.extraHeader=", *args]
        try:
            proc = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, timeout=240)
        except (OSError, subprocess.TimeoutExpired):
            raise GateError("public native Git operation failed or timed out") from None
        if proc.returncode:
            raise GateError("public native Git " + args[0] + " failed with exit " + str(proc.returncode))
        return proc.stdout

    def git(self, *args):
        return self._run(list(args), cwd=self.directory)

    def entry(self, path):
        raw = self.git("ls-tree", "-z", "--full-tree", "HEAD", "--", path)
        if not raw:
            return None
        entries = raw.rstrip(b"\0").split(b"\0")
        require(len(entries) == 1, "unexpected native Git path expansion")
        meta, name = entries[0].split(b"\t", 1)
        require(name.decode() == path, "native Git returned a different path")
        mode, kind, value = meta.decode().split()
        return {"mode": mode, "type": kind, "sha": oid(value)}

    def pull(self):
        require(self.git("remote", "get-url", "origin").decode().strip() == REMOTE
                and self.git("symbolic-ref", "--short", "HEAD").decode().strip() == BRANCH,
                "mirror remote/branch changed")
        require(not self.git("status", "--porcelain", "--untracked-files=all"),
                "mirror has local edits")
        self.git("pull", "--rebase", "--no-autostash", "origin", BRANCH)
        require(not self.git("status", "--porcelain", "--untracked-files=all"),
                "mirror changed during pull")
        ancestors = set()
        for path in ALLOWED_PATHS:
            parts = path.split("/")
            ancestors.update("/".join(parts[:n]) for n in range(1, len(parts)))
        for path in sorted(ancestors):
            entry = self.entry(path)
            require(entry is None or (entry["mode"] == "040000" and entry["type"] == "tree"),
                    "archive destination ancestor is not a directory")
        return {
            "head": oid(self.git("rev-parse", "HEAD").decode().strip()),
            "tree": oid(self.git("rev-parse", "HEAD^{tree}").decode().strip()),
            "entries": {p: e for p in sorted(ALLOWED_PATHS) if (e := self.entry(p)) is not None},
        }

    def read(self, entry, expected_size):
        if entry["type"] != "blob" or entry["mode"] != "100644":
            raise Collision("existing gate destination is not a regular file")
        if int(self.git("cat-file", "-s", entry["sha"]).decode().strip()) != expected_size:
            raise Collision("existing gate destination has different length")
        data = self.git("cat-file", "blob", entry["sha"])
        require(len(data) == expected_size and binding(data)["git_blob"] == entry["sha"],
                "native blob read changed identity")
        return data


def build_desired(api, mirror, initial):
    require(len(ARTIFACTS) == 2 and len(ZIP_PATHS) == 2 and len(ALLOWED_PATHS) == 3,
            "fixed archive whitelist dimensions changed")
    desired, artifacts = {}, []
    for spec in ARTIFACTS:
        context = api.context(spec)
        path = ZIP_PATHS[spec["id"]]
        entry = initial["entries"].get(path)
        data = api.download(spec) if entry is None else mirror.read(entry, spec["size"])
        expected = {"bytes": spec["size"], "sha256": spec["sha256"], "git_blob": spec["git_blob"]}
        require(binding(data) == expected, "original ZIP exact identity differs")
        desired[path] = data
        artifacts.append({"quadrant": spec["quadrant"], "artifact_id": spec["id"],
                          "name": spec["name"], "repository_path": path,
                          **expected, "terminal_context": context})
    receipt = {
        "schema_version": 1, "session_id": SESSION,
        "status": "EXACT_ORIGINAL_ZIP_BYTES_AUTHENTICATED",
        "scope": "Original Q3/Q4 ZIP durability only; no new proof acceptance or code execution.",
        "claim_commit": CLAIM_COMMIT, "original_source_commit": SOURCE_COMMIT,
        "original_activation_commit": EVENT_SHA,
        "archiver_source": binding(Path(__file__).read_bytes()),
        "artifacts": artifacts, "zip_count": 2,
        "zip_bytes": sum(s["size"] for s in ARTIFACTS),
        "new_lean_execution": False, "new_kernel_execution": False,
        "archive_member_execution": False, "archive_extraction": False,
        "official_stock_accepted": False, "root_problem_proved": False,
        "upstream_publication": False,
        "persistence_scope": {"repository": REPOSITORY, "ref": REF,
                              "files": sorted(ALLOWED_PATHS),
                              "policy": "add missing or accept identical bytes only; any conflict aborts"},
        "proof_acceptance": "Separate unchanged original-reader reports under quadrant3/ and quadrant4/."
    }
    desired[RECEIPT] = json_bytes(receipt)
    require(set(desired) == ALLOWED_PATHS, "desired path set escaped exact whitelist")
    return desired, receipt

def missing_paths(mirror, snapshot, desired):
    missing = []
    for path, data in sorted(desired.items()):
        entry = snapshot["entries"].get(path)
        if entry is None:
            missing.append(path)
        elif (entry["type"] != "blob" or entry["mode"] != "100644"
              or entry["sha"] != binding(data)["git_blob"]
              or mirror.read(entry, len(data)) != data):
            raise Collision("existing gate destination differs: " + path)
    return missing


def persist(api, mirror, publish=False):
    api.validate_repository()
    initial = mirror.pull()
    desired, receipt = build_desired(api, mirror, initial)
    summary = {
        "scope": "E107 original Q3/Q4 ZIP durability only",
        "validation_status": receipt["status"],
        "validation_receipt": {"path": RECEIPT, **binding(desired[RECEIPT])},
        "zip_count": 2, "zip_bytes": receipt["zip_bytes"],
        "zip_bindings": [{"path": ZIP_PATHS[s["id"]], **binding(desired[ZIP_PATHS[s["id"]]])}
                         for s in ARTIFACTS],
        "original_runs": [s["run_id"] for s in ARTIFACTS],
        "new_lean_or_kernel_execution": False,
        "archive_execution": False, "proof_acceptance": "separate original-reader reports"
    }
    missing = missing_paths(mirror, initial, desired)
    if not publish:
        return {**summary, "mode": "read-only-preflight", "observed_head": initial["head"],
                "source_commit": initial["head"] if not missing else None,
                "missing_paths": missing, "remote_writes": False}
    uploaded = {}
    for attempt in range(MAX_ATTEMPTS):
        current = mirror.pull()
        missing = missing_paths(mirror, current, desired)
        if not missing:
            return {**summary, "mode": "already-identical", "source_commit": current["head"],
                    "observed_head": current["head"], "attempts": attempt + 1}
        if api.ref_head() != current["head"]:
            time.sleep(min(0.25 * (attempt + 1), 2))
            continue
        for path in missing:
            if path not in uploaded:
                uploaded[path] = api.blob(desired[path])
        tree = api.tree(current["tree"], {p: uploaded[p] for p in missing})
        draft = api.commit(current["head"], tree)
        before_cas = mirror.pull()
        now_missing = missing_paths(mirror, before_cas, desired)
        if not now_missing:
            return {**summary, "mode": "already-identical", "source_commit": before_cas["head"],
                    "observed_head": before_cas["head"], "attempts": attempt + 1}
        if before_cas["head"] != current["head"]:
            time.sleep(min(0.25 * (attempt + 1), 2))
            continue
        error = None
        try:
            api.cas(current["head"], draft)
        except GateError as exc:
            error = str(exc)
        # Read the actual public branch after every result, including HTTP timeout.
        after = mirror.pull()
        remaining = missing_paths(mirror, after, desired)
        if not remaining:
            return {**summary, "mode": "persisted" if error is None else "present-after-cas-error",
                    "parent": current["head"], "attempted_commit": draft,
                    "observed_head": after["head"], "source_commit": after["head"],
                    "attempted_commit_is_observed_head": after["head"] == draft,
                    "attempts": attempt + 1}
        if after["head"] == current["head"]:
            raise RemoteError("ref update was not observed after readback"
                              + ("; " + error if error else ""))
        time.sleep(min(0.25 * (attempt + 1), 2))
    raise GateError("concurrent-head retry budget exhausted; no forced update")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--publish", action="store_true")
    cli.add_argument("--output", required=True)
    args = cli.parse_args()
    require(os.environ.get("GITHUB_ACTIONS") == "true"
            and os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
            and os.environ.get("GITHUB_REF") == REF
            and os.environ.get("GITHUB_EVENT_NAME") in ("push", "workflow_dispatch"),
            "requires the owned hosted GitHub Actions branch")
    oid(os.environ.get("GITHUB_SHA"))
    token = os.environ.get("GH_TOKEN")
    require(isinstance(token, str) and bool(token), "hosted API token missing")
    output = Path(args.output)
    require(output.name == "archive-publication.json" and not output.is_symlink()
            and output.resolve().parent == Path.cwd().resolve(),
            "output must be the fixed working-directory receipt")
    with tempfile.TemporaryDirectory(prefix="e107-q3-q4-941d-") as folder:
        mirror = GitMirror(Path(folder) / "mirror")
        report = persist(GitHub(token), mirror, args.publish)
    output.write_bytes(json_bytes(report))
    print(json.dumps(report, indent=2, sort_keys=True))

if __name__ == "__main__":
    try:
        main()
    except (GateError, OSError, ValueError, KeyError) as error:
        print("Original ZIP archival failed: " + str(error), file=sys.stderr)
        raise SystemExit(1)
