#!/usr/bin/env python3
"""Publish exactly bound candidate or evidence bytes for E1052 rows 748, 750, or 751.

Default: read-only remote preflight. --publish permits only new files under the
selected row's two owned prefixes. Existing identical bytes are reused; any
conflict aborts. This script performs no Lean check and infers no acceptance.

Manifest schema:
  {"schema_version": 1, "session_id": SESSION, "row": 748,
   "kind": "candidate" or "evidence",
   "entries": [{"local_path": "relative/path", "repository_path": "owned/path",
                "bytes": 123, "sha256": "64 lowercase hex digits"}]}

--output optionally writes the final JSON report as well as stdout.
source_commit is non-null only when every desired byte is present at that
observed immutable commit. GH_TOKEN is used only by the GitHub API transport.
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import http.client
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

REPOSITORY = "tharunekam/math-work"
REPOSITORY_ID = 1481102258
BRANCH = "swarm/problem-Erdos1052.erdos_1052"
REF = "refs/heads/" + BRANCH
REMOTE = "https://github.com/" + REPOSITORY + ".git"
API_ROOT = "https://api.github.com"
SESSION = "sess-20261214-0559-941d"
MAX_FILES = 512
MAX_FILE_BYTES = 95_000_000
MAX_TOTAL_BYTES = 256_000_000
JSON_LIMIT = 2_000_000
MAX_ATTEMPTS = 12
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")
SAFE_PATH = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_.-]*(?:/[A-Za-z0-9_][A-Za-z0-9_.-]*)*\Z")


class PublishError(RuntimeError):
    pass


class RemoteError(PublishError):
    pass


class Collision(PublishError):
    pass


def require(condition, message):
    if not condition:
        raise PublishError(message)


def oid(value):
    require(isinstance(value, str) and HEX40.fullmatch(value), "invalid Git object ID")
    return value


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def blob_oid(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def pairs(items):
    result = {}
    for key, value in items:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result


def read_json(raw):
    try:
        return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs,
                          parse_constant=lambda value: (_ for _ in ()).throw(
                              PublishError("non-finite JSON number")))
    except (UnicodeError, ValueError):
        raise PublishError("invalid UTF-8 JSON") from None


def relative_path(value):
    require(isinstance(value, str) and SAFE_PATH.fullmatch(value)
            and str(PurePosixPath(value)) == value
            and not PurePosixPath(value).is_absolute()
            and all(p not in (".", "..") for p in PurePosixPath(value).parts),
            "invalid canonical relative path")
    return value


def prefixes(row):
    require(type(row) is int and row in (748, 750, 751), "row must be 748, 750, or 751")
    return ("lemmas/E1052Session941d/Row" + str(row),
            "verification/erdos1052/session-941d/rows748-751/row" + str(row))


def owned_path(row, value):
    value = relative_path(value)
    lean, evidence = prefixes(row)
    if value.startswith(lean + "/"):
        name = value[len(lean) + 1:]
        require("/" not in name and name.endswith(".lean"),
                "Lean destination must be a direct .lean file in the selected row")
    else:
        require(value.startswith(evidence + "/"), "destination is outside selected row ownership")
    return value


def load_manifest(path, root, row):
    require(not path.is_symlink() and path.is_file(), "manifest must be a regular file")
    require(path.stat().st_size <= JSON_LIMIT, "manifest exceeds size bound")
    raw = path.read_bytes()
    manifest = read_json(raw)
    require(isinstance(manifest, dict) and set(manifest) == {
        "schema_version", "session_id", "row", "kind", "entries"},
        "unexpected manifest fields")
    require(type(manifest["schema_version"]) is int and manifest["schema_version"] == 1
            and manifest["session_id"] == SESSION and type(manifest["row"]) is int
            and manifest["row"] == row and manifest["kind"] in ("candidate", "evidence"),
            "manifest identity/kind mismatch")
    entries = manifest["entries"]
    require(isinstance(entries, list) and 1 <= len(entries) <= MAX_FILES,
            "invalid manifest entry count")
    desired = {}
    bindings = []
    local_paths = set()
    total = 0
    for entry in entries:
        require(isinstance(entry, dict) and set(entry) == {
            "local_path", "repository_path", "bytes", "sha256"}, "unexpected entry fields")
        local = relative_path(entry["local_path"])
        target = owned_path(row, entry["repository_path"])
        require(local not in local_paths and target not in desired, "duplicate manifest path")
        local_paths.add(local)
        size = entry["bytes"]
        digest = entry["sha256"]
        require(type(size) is int and 0 <= size <= MAX_FILE_BYTES
                and isinstance(digest, str) and HEX64.fullmatch(digest),
                "invalid byte/SHA256 binding")
        total += size
        require(total <= MAX_TOTAL_BYTES, "manifest exceeds total byte bound")
        candidate = root
        for component in PurePosixPath(local).parts:
            candidate = candidate / component
            require(not candidate.is_symlink(), "local source has a symlink component")
        require(candidate.is_file() and candidate.resolve().is_relative_to(root),
                "local source is missing or escapes root")
        require(candidate.stat().st_size == size, "local byte length mismatch: " + local)
        data = candidate.read_bytes()
        require(len(data) == size and sha256(data) == digest, "local SHA256 mismatch: " + local)
        if target.endswith(".lean"):
            try:
                data.decode("utf-8")
            except UnicodeError:
                raise PublishError("Lean candidate must be UTF-8 text") from None
        desired[target] = data
        bindings.append(dict(entry, git_blob=blob_oid(data)))
    targets = set(desired)
    require(all(not any("/".join(p.split("/")[:n]) in targets
                        for n in range(1, len(p.split("/")))) for p in targets),
            "manifest destinations have a file/directory conflict")
    return manifest, desired, {
        "manifest_sha256": sha256(raw), "manifest_bytes": len(raw),
        "file_count": len(desired), "total_bytes": total,
        "bindings": sorted(bindings, key=lambda x: x["repository_path"]),
        "scope": manifest["kind"] + " byte persistence only; no proof acceptance inferred",
    }


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class GitHub:
    """Only api.github.com receives GH_TOKEN; automatic redirects are disabled."""

    def __init__(self, token):
        self._token = token
        self.opener = urllib.request.build_opener(NoRedirect())
        self.node_id = None

    def api(self, method, path, value=None, expected=(200,)):
        require(path.startswith("/") and not path.startswith("//"), "invalid API path")
        headers = {
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "E1052RowPublisher941d",
        }
        if self._token:
            headers["Authorization"] = "Bearer " + self._token
        data = None if value is None else json.dumps(value).encode()
        if data is not None:
            headers["Content-Type"] = "application/json"
        request = urllib.request.Request(API_ROOT + path, data=data, headers=headers, method=method)
        try:
            response = self.opener.open(request, timeout=60)
        except urllib.error.HTTPError as error:
            response = error
        except (urllib.error.URLError, TimeoutError, OSError, http.client.HTTPException):
            raise RemoteError("GitHub API transport failed") from None
        try:
            with response:
                status = response.status
                raw = response.read(JSON_LIMIT + 1)
        except (TimeoutError, OSError, http.client.HTTPException):
            raise RemoteError("GitHub API response read failed") from None
        require(len(raw) <= JSON_LIMIT, "GitHub response exceeded byte bound")
        if status not in expected:
            raise RemoteError("GitHub API returned HTTP " + str(status))
        try:
            result = read_json(raw)
        except PublishError:
            raise RemoteError("GitHub API returned invalid JSON") from None
        require(isinstance(result, dict), "GitHub response must be an object")
        return result

    def validate_repository(self):
        q = self.api("GET", "/repos/" + REPOSITORY)
        require(q.get("id") == REPOSITORY_ID and q.get("full_name") == REPOSITORY
                and q.get("private") is False and isinstance(q.get("node_id"), str),
                "repository identity/public-read mismatch")
        self.node_id = q["node_id"]

    def ref_head(self):
        q = self.api("GET", "/repos/" + REPOSITORY + "/git/ref/heads/" + BRANCH)
        require(q.get("ref") == REF and q.get("object", {}).get("type") == "commit",
                "target ref mismatch")
        return oid(q["object"]["sha"])

    def blob(self, data):
        q = self.api("POST", "/repos/" + REPOSITORY + "/git/blobs", {
            "encoding": "base64", "content": base64.b64encode(data).decode("ascii"),
        }, expected=(201,))
        value = oid(q["sha"])
        require(value == blob_oid(data), "created blob identity mismatch")
        return value

    def tree(self, base_tree, entries, row):
        require(all(owned_path(row, p) == p for p in entries), "tree scope mismatch")
        q = self.api("POST", "/repos/" + REPOSITORY + "/git/trees", {
            "base_tree": oid(base_tree),
            "tree": [{"path": path, "mode": "100644", "type": "blob", "sha": oid(value)}
                     for path, value in sorted(entries.items())],
        }, expected=(201,))
        return oid(q["sha"])

    def commit(self, parent, tree, row, kind):
        message = ("[problem-Erdos1052.erdos_1052][" + SESSION + "] checkpoint: row "
                   + str(row) + " " + kind + " bytes | remaining sorrys: unverified; "
                   "persistence only, no acceptance inferred")
        q = self.api("POST", "/repos/" + REPOSITORY + "/git/commits", {
            "message": message, "tree": oid(tree), "parents": [oid(parent)],
        }, expected=(201,))
        require([p["sha"] for p in q["parents"]] == [parent] and q["tree"]["sha"] == tree,
                "created commit binding mismatch")
        return oid(q["sha"])

    def cas(self, before, after, row, kind):
        require(self.node_id is not None, "repository is not validated")
        q = self.api("POST", "/graphql", {
            "query": ("mutation($input: UpdateRefsInput!) { "
                      "updateRefs(input: $input) { clientMutationId } }"),
            "variables": {"input": {
                "repositoryId": self.node_id,
                "clientMutationId": SESSION + "-row" + str(row) + "-" + kind + "-" + before[:12],
                "refUpdates": [{"name": REF, "beforeOid": oid(before),
                                "afterOid": oid(after), "force": False}],
            }},
        })
        if q.get("errors"):
            # Do not echo remote response text or credentials into workflow logs.
            raise RemoteError("GitHub GraphQL rejected the beforeOid ref update")
        require(isinstance(q.get("data"), dict) and q["data"].get("updateRefs") is not None,
                "GitHub returned no ref update result")


class GitMirror:
    """Isolated public native read checkout; never receives API credentials."""

    def __init__(self, directory, row, desired_paths):
        self.directory = Path(directory)
        self.paths = sorted(desired_paths)
        self.row = row
        require(not self.directory.exists(), "mirror destination already exists")
        self._run(["clone", "--filter=blob:none", "--no-checkout", "--depth=1",
                   "--no-tags", "--single-branch", "--branch", BRANCH,
                   REMOTE, str(self.directory)], cwd=None)
        self.git("sparse-checkout", "init", "--cone")
        self.git("sparse-checkout", "set", *prefixes(row))
        self.git("checkout", "--quiet", BRANCH)

    def _run(self, args, cwd):
        env = {key: value for key, value in os.environ.items()
               if key not in ("GH_TOKEN", "GITHUB_TOKEN", "SSH_ASKPASS")
               and not key.startswith("GIT_")}
        env.update(GIT_TERMINAL_PROMPT="0", GIT_CONFIG_NOSYSTEM="1",
                   GIT_CONFIG_GLOBAL=os.devnull)
        command = ["git", "-c", "credential.helper=", "-c", "core.askPass=",
                   "-c", "http.extraHeader=", *args]
        try:
            proc = subprocess.run(command, cwd=cwd, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, timeout=240)
        except (OSError, subprocess.TimeoutExpired):
            raise PublishError("public native Git operation failed or timed out") from None
        if proc.returncode:
            raise PublishError("public native Git " + args[0] + " failed with exit "
                               + str(proc.returncode))
        return proc.stdout

    def git(self, *args):
        return self._run(list(args), cwd=self.directory)

    def entry(self, path):
        raw = self.git("ls-tree", "-z", "--full-tree", "HEAD", "--", path)
        if not raw:
            return None
        records = raw.rstrip(b"\0").split(b"\0")
        require(len(records) == 1, "unexpected native Git path expansion")
        meta, name = records[0].split(b"\t", 1)
        require(name.decode() == path, "native Git returned a different path")
        mode, kind, value = meta.decode().split()
        return {"mode": mode, "type": kind, "sha": oid(value)}

    def pull(self):
        require(self.git("remote", "get-url", "origin").decode().strip() == REMOTE,
                "public mirror remote changed")
        require(self.git("symbolic-ref", "--short", "HEAD").decode().strip() == BRANCH,
                "public mirror branch changed")
        require(not self.git("status", "--porcelain", "--untracked-files=all"),
                "mirror has local edits")
        self.git("pull", "--rebase", "--no-autostash", "origin", BRANCH)
        require(not self.git("status", "--porcelain", "--untracked-files=all"),
                "mirror changed during pull")
        ancestors = {"/".join(p.split("/")[:n]) for p in self.paths
                     for n in range(1, len(p.split("/")))}
        for parent in sorted(ancestors):
            entry = self.entry(parent)
            require(entry is None or (entry["type"] == "tree" and entry["mode"] == "040000"),
                    "destination ancestor is not a directory")
        return {
            "head": oid(self.git("rev-parse", "HEAD").decode().strip()),
            "tree": oid(self.git("rev-parse", "HEAD^{tree}").decode().strip()),
            "entries": {p: e for p in self.paths if (e := self.entry(p)) is not None},
        }

    def same_bytes(self, entry, desired):
        if entry["type"] != "blob" or entry["mode"] != "100644":
            return False
        if entry["sha"] != blob_oid(desired):
            return False
        if int(self.git("cat-file", "-s", entry["sha"]).decode().strip()) != len(desired):
            return False
        data = self.git("cat-file", "blob", entry["sha"])
        return data == desired and sha256(data) == sha256(desired)


def missing_paths(mirror, snapshot, desired):
    missing = []
    for path, data in sorted(desired.items()):
        entry = snapshot["entries"].get(path)
        if entry is None:
            missing.append(path)
        elif not mirror.same_bytes(entry, data):
            raise Collision("existing destination differs: " + path)
    return missing


def persist(api, mirror, desired, row, kind, publish):
    api.validate_repository()
    initial = mirror.pull()
    missing = missing_paths(mirror, initial, desired)
    if not publish:
        return {
            "mode": "read-only-preflight", "observed_head": initial["head"],
            "source_commit": initial["head"] if not missing else None,
            "missing_paths": missing, "remote_writes": False,
        }
    uploaded = {}
    for attempt in range(MAX_ATTEMPTS):
        current = mirror.pull()
        missing = missing_paths(mirror, current, desired)
        if not missing:
            return {"mode": "already-identical", "source_commit": current["head"],
                    "observed_head": current["head"], "attempts": attempt + 1}
        if api.ref_head() != current["head"]:
            time.sleep(min(0.25 * (attempt + 1), 2))
            continue
        for path in missing:
            if path not in uploaded:
                uploaded[path] = api.blob(desired[path])
        tree = api.tree(current["tree"], {p: uploaded[p] for p in missing}, row)
        draft = api.commit(current["head"], tree, row, kind)
        # Required pull --rebase immediately before every attempted remote update.
        before_cas = mirror.pull()
        missing_now = missing_paths(mirror, before_cas, desired)
        if not missing_now:
            return {"mode": "already-identical", "source_commit": before_cas["head"],
                    "observed_head": before_cas["head"], "attempts": attempt + 1}
        if before_cas["head"] != current["head"]:
            time.sleep(min(0.25 * (attempt + 1), 2))
            continue
        error = None
        try:
            api.cas(current["head"], draft, row, kind)
        except (RemoteError, PublishError) as exc:
            error = str(exc)
        # Inspect actual public Git state after success, timeout, or GraphQL error
        # before deciding whether any retry is necessary.
        after = mirror.pull()
        remaining = missing_paths(mirror, after, desired)
        if not remaining:
            return {
                "mode": "persisted" if error is None else "present-after-cas-error",
                "source_commit": after["head"], "observed_head": after["head"],
                "parent": current["head"], "attempted_commit": draft,
                "attempted_commit_is_observed_head": after["head"] == draft,
                "attempts": attempt + 1,
            }
        if after["head"] == current["head"]:
            raise RemoteError("ref update was not observed after readback"
                              + ("; " + error if error else ""))
        time.sleep(min(0.25 * (attempt + 1), 2))
    raise PublishError("concurrent-head retry budget exhausted; no forced update")


def write_report(path, report, protected):
    require(not path.is_symlink(), "report destination is a symlink")
    require(path.resolve() not in protected, "report would replace an input file")
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = None
    try:
        with tempfile.NamedTemporaryFile(dir=path.parent, prefix=".publisher-", delete=False) as out:
            temporary = Path(out.name)
            out.write(json_bytes(report))
        os.replace(temporary, path)
    finally:
        if temporary is not None and temporary.exists():
            temporary.unlink()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--row", type=int, choices=(748, 750, 751), required=True)
    cli.add_argument("--manifest", required=True)
    cli.add_argument("--root", required=True)
    cli.add_argument("--publish", action="store_true")
    cli.add_argument("--output")
    args = cli.parse_args()
    original_root = Path(args.root)
    require(not original_root.is_symlink() and original_root.is_dir(),
            "root must be a real directory")
    root = original_root.resolve()
    manifest_path = Path(args.manifest)
    manifest, desired, metadata = load_manifest(manifest_path, root, args.row)
    token = os.environ.get("GH_TOKEN")
    if args.publish:
        require(os.environ.get("GITHUB_ACTIONS") == "true"
                and os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
                and os.environ.get("GITHUB_REF") == REF
                and os.environ.get("GITHUB_EVENT_NAME") in ("push", "workflow_dispatch"),
                "publishing requires the owned GitHub Actions branch")
        oid(os.environ.get("GITHUB_SHA"))
        require(isinstance(token, str) and bool(token), "GH_TOKEN is required for publishing")
    protected = {manifest_path.resolve(), Path(__file__).resolve()} | {
        (root / e["local_path"]).resolve() for e in manifest["entries"]
    }
    output = Path(args.output) if args.output else None
    if output is not None:
        require(not output.is_symlink() and output.resolve() not in protected,
                "report would overwrite an input or symlink")
    with tempfile.TemporaryDirectory(prefix="e1052-941d-row" + str(args.row) + "-") as folder:
        mirror = GitMirror(Path(folder) / "mirror", args.row, desired)
        outcome = persist(GitHub(token), mirror, desired, args.row, manifest["kind"], args.publish)
    report = {
        "schema_version": 1, "session_id": SESSION, "row": args.row,
        "kind": manifest["kind"], "repository": REPOSITORY, "ref": REF,
        "publisher_sha256": sha256(Path(__file__).read_bytes()),
        "acceptance": "not_inferred", **metadata, **outcome,
    }
    if output is not None:
        write_report(output, report, protected)
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (PublishError, OSError, ValueError) as error:
        # All operational errors above are credential-free; never print request bodies.
        print("Row publication failed: " + str(error), file=sys.stderr)
        raise SystemExit(1)
