#!/usr/bin/env python3
"""Validate and persist the exact thirteen GPath gate ZIPs and their receipt.

Default is hosted read-only preflight. --publish writes only the fixed gate-run
directory via a fresh-head compare-and-swap. No downloaded source is executed.
"""
from __future__ import annotations

import argparse
import base64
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
sys.path.insert(0, str(Path(__file__).resolve().parent))
from gate_validation import (
    ARTIFACTS, ATTEMPT, BRANCH, CONTROL_SHA, EVENT_SHA, GateError, REPAIR_RUN,
    REPOSITORY, REPOSITORY_ID, RUN_ID, SESSION, SCOPE, binding, json_bytes,
    json_read, require, sha, validate_all,
)

REF = "refs/heads/" + BRANCH
REMOTE = "https://github.com/" + REPOSITORY + ".git"
API_ROOT = "https://api.github.com"
TARGET = "verification/erdos128/session-941d/gate-run-49229106807"
RECEIPT = TARGET + "/validation.json"
CHECKSUMS = TARGET + "/SHA256SUMS"
ZIP_PATHS = {s["id"]: TARGET + "/" + s["name"] + ".zip" for s in ARTIFACTS}
ALLOWED_PATHS = frozenset(ZIP_PATHS.values()) | {RECEIPT, CHECKSUMS}
JSON_LIMIT = 2_000_000
MAX_ATTEMPTS = 12
MESSAGE = ("[problem-Erdos128.erdos_128][" + SESSION + "] checkpoint: preserve validated "
           "GPath donor and support gate | remaining sorrys: 0 in scoped gate; E128 root open")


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
        headers = {"Accept": accept, "User-Agent": "E128GateArchive941d"}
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

    def context(self):
        base = "/repos/" + REPOSITORY + "/actions/runs/"
        return {
            "proof_run": self.api("GET", base + str(RUN_ID) + "/attempts/1"),
            "proof_jobs": self.api("GET", base + str(RUN_ID) + "/attempts/1/jobs?per_page=100"),
            "repair_run": self.api("GET", base + str(REPAIR_RUN) + "/attempts/1"),
            "repair_jobs": self.api("GET", base + str(REPAIR_RUN) + "/attempts/1/jobs?per_page=100"),
        }

    def download(self, spec):
        base = "/repos/" + REPOSITORY + "/actions/artifacts/" + str(spec["id"])
        meta = self.api("GET", base)
        require(meta["id"] == spec["id"] and meta["name"] == spec["name"]
                and meta["size_in_bytes"] == spec["size"]
                and meta["digest"] == "sha256:" + spec["sha256"] and meta["expired"] is False,
                "proof artifact API metadata mismatch")
        run = meta["workflow_run"]
        require(run["id"] == RUN_ID and run["head_sha"] == EVENT_SHA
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
                "clientMutationId": SESSION + "-gate49229106807-" + before[:12],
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
        parts = TARGET.split("/")
        for n in range(1, len(parts) + 1):
            entry = self.entry("/".join(parts[:n]))
            require(entry is None or (entry["mode"] == "040000" and entry["type"] == "tree"),
                    "gate destination ancestor is not a directory")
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
    require(len(ARTIFACTS) == 13 and len(ZIP_PATHS) == 13 and len(ALLOWED_PATHS) == 15,
            "fixed gate whitelist dimensions changed")
    payloads, desired = {}, {}
    for spec in ARTIFACTS:
        path = ZIP_PATHS[spec["id"]]
        entry = initial["entries"].get(path)
        data = api.download(spec) if entry is None else mirror.read(entry, spec["size"])
        require(len(data) == spec["size"] and sha(data) == spec["sha256"],
                "existing proof ZIP conflicts with immutable pin")
        payloads[spec["id"]] = data
        desired[path] = data
    receipt = validate_all(payloads, api.context())
    here = Path(__file__).resolve().parent
    receipt["validator_source"] = binding((here / "gate_validation.py").read_bytes())
    receipt["archiver_source"] = binding(Path(__file__).read_bytes())
    receipt["persistence_scope"] = {
        "repository": REPOSITORY, "ref": REF, "directory": TARGET,
        "files": sorted(ALLOWED_PATHS), "policy": "existing identical bytes only; conflicts abort",
    }
    desired[RECEIPT] = json_bytes(receipt)
    desired[CHECKSUMS] = "".join(
        sha(data) + "  " + path[len(TARGET) + 1:] + "\n"
        for path, data in sorted(desired.items())
    ).encode()
    require(set(desired) == ALLOWED_PATHS, "desired path set escaped fixed whitelist")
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
        "scope": SCOPE, "validation_status": receipt["status"],
        "validation_receipt": {"path": RECEIPT, **binding(desired[RECEIPT])},
        "counts": receipt["counts"], "zip_count": 13,
        "zip_bytes": receipt["artifact_bytes"], "proof_run": RUN_ID,
        "proof_run_conclusion": "failure", "proof_jobs_conclusion": "success",
        "separate_archive_repair_run": REPAIR_RUN, "separate_archive_repair_conclusion": "success",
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
    cli.add_argument("--output", help="write the final publication/preflight summary JSON")
    args = cli.parse_args()
    require(os.environ.get("GITHUB_ACTIONS") == "true"
            and os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
            and os.environ.get("GITHUB_REF") == REF
            and os.environ.get("GITHUB_EVENT_NAME") in ("push", "workflow_dispatch"),
            "requires the owned hosted GitHub Actions branch")
    oid(os.environ.get("GITHUB_SHA"))
    token = os.environ.get("GH_TOKEN")
    require(isinstance(token, str) and bool(token), "GH_TOKEN is required for hosted API reads")
    output = Path(args.output) if args.output else None
    if output is not None:
        here = Path(__file__).resolve().parent
        protected = {Path(__file__).resolve(), here / "gate_validation.py",
                     here / "pins.json", here / "request.json"}
        require(not output.is_symlink() and output.resolve() not in protected,
                "output would replace a control input")
    with tempfile.TemporaryDirectory(prefix="e128-gate-941d-") as folder:
        mirror = GitMirror(Path(folder) / "mirror")
        report = persist(GitHub(token), mirror, args.publish)
    if output is not None:
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_bytes(json_bytes(report))
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (GateError, OSError, ValueError) as error:
        print("Gate archival failed: " + str(error), file=sys.stderr)
        raise SystemExit(1)
