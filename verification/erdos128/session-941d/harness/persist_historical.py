"""Persist exactly fourteen authenticated historical ZIPs; never execute their contents.

Run only in a separate, explicitly contents:write GitHub Actions job.  The proof
jobs remain read-only.  The default mode is a read-only preflight; --publish is
required for all remote writes.  No workflow is activated by this program.
"""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request

REPOSITORY = "tharunekam/math-work"
REPOSITORY_ID = 1481102258
BRANCH = "swarm/problem-Erdos128.erdos_128"
REF = "refs/heads/" + BRANCH
SESSION = "sess-20261214-0559-941d"
HISTORICAL_RUN = 47996453890
HISTORICAL_HEAD = "f3cf526450479c738223ebe74b4e9262641d5741"
HISTORICAL_PLAN = "bee1b4bfe3f53a1c6efe602e999adccbc6034e01791b0fa15a16a019d4efe10a"
ARCHIVE_DIR = "verification/erdos128/session-941d/historical/archives"
CHECKSUM_PATH = ARCHIVE_DIR + "/SHA256SUMS"
RECEIPT_PATH = ARCHIVE_DIR + "/persistence.json"
API_ROOT = "https://api.github.com"
REMOTE = "https://github.com/" + REPOSITORY + ".git"
JSON_LIMIT = 2_000_000
REQUEST_TIMEOUT = 60
MAX_ATTEMPTS = 12
APPROVED = [
  {
    "id": 16353412566,
    "name": "gpath-real-theorem",
    "size": 41119,
    "sha256": "3d5394c627a78739a5e10d96f5360a4684efb78258ba7ca9d5ec16d64c536131",
    "path": "verification/erdos128/session-941d/historical/archives/gpath-real-theorem.zip"
  },
  {
    "id": 16295500984,
    "name": "gpath-shard-0-reports",
    "size": 108332,
    "sha256": "dfd6ddc69c6bc826cee29f2af6d53894d26bd4b224301e4c1728cf304c7d2bd7",
    "path": "verification/erdos128/session-941d/historical/archives/gpath-shard-0-reports.zip"
  },
  {
    "id": 16294587603,
    "name": "gpath-shard-1-reports",
    "size": 124271,
    "sha256": "5a0fa3298c0a215abd09d9a898511c1eaa07bbc5fb9de420900dcdcdba73743f",
    "path": "verification/erdos128/session-941d/historical/archives/gpath-shard-1-reports.zip"
  },
  {
    "id": 16350807267,
    "name": "gpath-shard-10-reports",
    "size": 123769,
    "sha256": "b5be2bdedb22a30fe8107c639c22f476545503a3c188441f10b99ba999f17fc4",
    "path": "verification/erdos128/session-941d/historical/archives/gpath-shard-10-reports.zip"
  },
  {
    "id": 16349123630,
    "name": "gpath-shard-11-reports",
    "size": 113609,
    "sha256": "377be8d5c99f3854d04e9cfeb60608f50424f39624b33c1f07232c0de4b03a29",
    "path": "verification/erdos128/session-941d/historical/archives/gpath-shard-11-reports.zip"
  },
  {
    "id": 16296927678,
    "name": "gpath-shard-2-reports",
    "size": 104420,
    "sha256": "64718e0bb4c80151ef602a61e5f26641498a8a3a8a0daf288564a4d71a0761d8",
    "path": "verification/erdos128/session-941d/historical/archives/gpath-shard-2-reports.zip"
  },
  {
    "id": 16294532043,
    "name": "gpath-shard-3-reports",
    "size": 122357,
    "sha256": "0b01929ff6483b7872b36b87445df4b6491228a6cb73e37ed8fcc3924f1bd05b",
    "path": "verification/erdos128/session-941d/historical/archives/gpath-shard-3-reports.zip"
  },
  {
    "id": 16331484854,
    "name": "gpath-shard-4-reports",
    "size": 124753,
    "sha256": "688cd89a2ead1b6eb30c8e2b57bf0cd74f87d28317c302a230f5e957bee2b66b",
    "path": "verification/erdos128/session-941d/historical/archives/gpath-shard-4-reports.zip"
  },
  {
    "id": 16334437756,
    "name": "gpath-shard-5-reports",
    "size": 112409,
    "sha256": "942c06a6890b96656523ac8985f7976e9c9cc9dfeba3356f30afe9b12cd4a9b0",
    "path": "verification/erdos128/session-941d/historical/archives/gpath-shard-5-reports.zip"
  },
  {
    "id": 16338080623,
    "name": "gpath-shard-6-reports",
    "size": 128652,
    "sha256": "b47dafedf58a753684a6469b2ae3ed43c3b74b4a0e161e21f5bd1e74df439300",
    "path": "verification/erdos128/session-941d/historical/archives/gpath-shard-6-reports.zip"
  },
  {
    "id": 16337135959,
    "name": "gpath-shard-7-reports",
    "size": 114891,
    "sha256": "b8c687d3ad0ea5a6e4a8404c7e5ebf7484868cdf46eac6c2de4b12f4b0220954",
    "path": "verification/erdos128/session-941d/historical/archives/gpath-shard-7-reports.zip"
  },
  {
    "id": 16347110612,
    "name": "gpath-shard-8-reports",
    "size": 126407,
    "sha256": "501cf1c88be1161463ad750cfda8c420ae852ea8347be1c0ee1f1a8e0194687a",
    "path": "verification/erdos128/session-941d/historical/archives/gpath-shard-8-reports.zip"
  },
  {
    "id": 16344984687,
    "name": "gpath-shard-9-reports",
    "size": 135122,
    "sha256": "c8b5a29dba90ad3eee34c24ff65f14cba08e0185b392a1b561dceb477bb779cc",
    "path": "verification/erdos128/session-941d/historical/archives/gpath-shard-9-reports.zip"
  },
  {
    "id": 16238897685,
    "name": "gpath-source",
    "size": 10332512,
    "sha256": "aef356bc3f74a345701da93e538f118bcf61b6b0cb3e0880f7d5894ac0e40593",
    "path": "verification/erdos128/session-941d/historical/archives/gpath-source.zip"
  }
]
APPROVED_PATHS = frozenset(a["path"] for a in APPROVED)
ALLOWED_PATHS = APPROVED_PATHS | {CHECKSUM_PATH, RECEIPT_PATH}
COMMIT_MESSAGE = (
    "[problem-Erdos128.erdos_128][" + SESSION + "] checkpoint: preserve exact "
    "historical ZIPs | remaining sorrys: 0 historical closure"
)


class ArchiveError(RuntimeError):
    pass


class RemoteError(ArchiveError):
    pass


class Collision(ArchiveError):
    pass


def require(condition, message):
    if not condition:
        raise ArchiveError(message)


def oid(value):
    require(isinstance(value, str) and re.fullmatch(r"[0-9a-f]{40}", value),
            "invalid Git object ID")
    return value


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def git_blob_oid(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def validate_constants():
    require(len(APPROVED) == len(APPROVED_PATHS) == 14, "archive count mismatch")
    expected = {"gpath-source", "gpath-real-theorem"} | {
        "gpath-shard-" + str(i) + "-reports" for i in range(12)
    }
    require({a["name"] for a in APPROVED} == expected, "archive name set mismatch")
    require(len({a["id"] for a in APPROVED}) == 14, "duplicate artifact ID")
    for a in APPROVED:
        require(a["path"] == ARCHIVE_DIR + "/" + a["name"] + ".zip",
                "noncanonical archive path")
        require(isinstance(a["id"], int) and a["id"] > 0, "invalid artifact ID")
        require(isinstance(a["size"], int) and 0 < a["size"] < 12_000_000,
                "invalid archive byte bound")
        require(re.fullmatch(r"[0-9a-f]{64}", a["sha256"]), "invalid digest")


def verify_archive(a, data):
    require(len(data) == a["size"], "artifact byte length mismatch: " + a["name"])
    require(sha256(data) == a["sha256"], "artifact SHA256 mismatch: " + a["name"])


def safe_storage_url(url):
    p = urllib.parse.urlsplit(url)
    host = (p.hostname or "").lower()
    try:
        valid_port = p.port in (None, 443)
    except ValueError:
        valid_port = False
    hosts = (".blob.core.windows.net", ".actions.githubusercontent.com",
             ".githubusercontent.com", ".s3.amazonaws.com")
    require(p.scheme == "https" and valid_port and not p.username and not p.password
            and not p.fragment and not any(c in url for c in "\r\n")
            and (host == "github.com" or any(host.endswith(s) for s in hosts)),
            "artifact redirect is outside approved HTTPS storage hosts")
    return url


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class Transport:
    """No automatic redirect can carry an Authorization header to another host."""

    def __init__(self):
        self.opener = urllib.request.build_opener(NoRedirect())

    def request(self, method, url, *, body=None, token=None,
                limit=JSON_LIMIT, accept="application/vnd.github+json"):
        headers = {"Accept": accept, "User-Agent": "E128HistoricalArchive941d"}
        if token is not None:
            require(urllib.parse.urlsplit(url).netloc == "api.github.com",
                    "refusing authenticated request outside api.github.com")
            headers["Authorization"] = "Bearer " + token
            headers["X-GitHub-Api-Version"] = "2022-11-28"
        if body is not None:
            headers["Content-Type"] = "application/json"
        req = urllib.request.Request(url, data=body, headers=headers, method=method)
        try:
            response = self.opener.open(req, timeout=REQUEST_TIMEOUT)
        except urllib.error.HTTPError as exc:
            response = exc
        except (urllib.error.URLError, TimeoutError, OSError):
            raise RemoteError("HTTP transport failed before receiving a response") from None
        try:
            with response:
                status = response.status
                response_headers = dict(response.headers)
                data = response.read(limit + 1)
        except (TimeoutError, OSError):
            raise RemoteError("HTTP response read failed") from None
        require(len(data) <= limit, "HTTP response exceeded its exact byte bound")
        return status, response_headers, data


class GitHub:
    def __init__(self, token, transport=None):
        self._token = token
        self.transport = transport or Transport()
        self.repository_node_id = None

    def api(self, method, path, value=None, expected=(200,)):
        require(path.startswith("/") and not path.startswith("//"),
                "invalid API path")
        data = None if value is None else json.dumps(value).encode()
        status, _, raw = self.transport.request(
            method, API_ROOT + path, body=data, token=self._token)
        if status not in expected:
            try:
                message = str(json.loads(raw).get("message", "request rejected"))
            except (ValueError, AttributeError):
                message = "request rejected"
            message = message.replace(self._token, "[redacted]")[:1000]
            raise RemoteError("GitHub HTTP " + str(status) + ": " + message)
        try:
            return json.loads(raw)
        except ValueError:
            raise RemoteError("GitHub returned invalid JSON") from None

    def validate_repository(self):
        q = self.api("GET", "/repos/" + REPOSITORY)
        require(q["id"] == REPOSITORY_ID and q["full_name"] == REPOSITORY,
                "repository identity mismatch")
        require(isinstance(q.get("node_id"), str), "repository node ID missing")
        self.repository_node_id = q["node_id"]

    def ref_head(self):
        q = self.api("GET", "/repos/" + REPOSITORY + "/git/ref/heads/" + BRANCH)
        require(q["ref"] == REF and q["object"]["type"] == "commit",
                "target ref mismatch")
        return oid(q["object"]["sha"])

    def download(self, a):
        p = "/repos/" + REPOSITORY + "/actions/artifacts/" + str(a["id"])
        metadata = self.api("GET", p)
        require(metadata["id"] == a["id"] and metadata["name"] == a["name"]
                and metadata["size_in_bytes"] == a["size"]
                and metadata["digest"] == "sha256:" + a["sha256"]
                and metadata["expired"] is False, "artifact metadata mismatch")
        w = metadata["workflow_run"]
        require(w["id"] == HISTORICAL_RUN
                and w["repository_id"] == REPOSITORY_ID
                and w["head_repository_id"] == REPOSITORY_ID
                and w["head_sha"] == HISTORICAL_HEAD,
                "artifact source/run binding mismatch")
        status, headers, data = self.transport.request(
            "GET", API_ROOT + p + "/zip", token=self._token, limit=a["size"],
            accept="application/vnd.github+json")
        if status == 200:
            verify_archive(a, data)
            return data
        require(status in (301, 302, 303, 307, 308),
                "artifact " + str(a["id"]) + " API download returned HTTP "
                + str(status)[:3] + " instead of a redirect")
        for _ in range(5):
            location = next((v for k, v in headers.items()
                             if k.lower() == "location"), None)
            require(isinstance(location, str), "artifact redirect has no location")
            location = safe_storage_url(location)
            # Deliberately omit both Authorization and the GitHub API token.
            status, headers, data = self.transport.request(
                "GET", location, token=None, limit=a["size"],
                accept="application/octet-stream")
            if status == 200:
                verify_archive(a, data)
                return data
            require(status in (301, 302, 303, 307, 308),
                    "artifact " + str(a["id"]) + " storage download returned HTTP "
                    + str(status)[:3])
        raise ArchiveError("artifact redirect limit exceeded")

    def blob(self, data):
        q = self.api("POST", "/repos/" + REPOSITORY + "/git/blobs",
                     {"encoding": "base64",
                      "content": base64.b64encode(data).decode("ascii")},
                     expected=(201,))
        actual = oid(q["sha"])
        require(actual == git_blob_oid(data), "created blob identity mismatch")
        return actual

    def tree(self, base_tree, entries):
        require(set(entries) <= ALLOWED_PATHS, "tree edit escaped owned paths")
        q = self.api("POST", "/repos/" + REPOSITORY + "/git/trees", {
            "base_tree": oid(base_tree),
            "tree": [{"path": p, "mode": "100644", "type": "blob", "sha": oid(s)}
                     for p, s in sorted(entries.items())],
        }, expected=(201,))
        return oid(q["sha"])

    def commit(self, parent, tree):
        q = self.api("POST", "/repos/" + REPOSITORY + "/git/commits", {
            "message": COMMIT_MESSAGE, "tree": oid(tree), "parents": [oid(parent)],
        }, expected=(201,))
        require([p["sha"] for p in q["parents"]] == [parent],
                "created commit parent mismatch")
        require(q["tree"]["sha"] == tree, "created commit tree mismatch")
        return oid(q["sha"])

    def cas(self, before, after):
        require(self.repository_node_id is not None, "repository not validated")
        query = ("mutation($input: UpdateRefsInput!) { "
                 "updateRefs(input: $input) { clientMutationId } }")
        q = self.api("POST", "/graphql", {
            "query": query,
            "variables": {"input": {
                "repositoryId": self.repository_node_id,
                "clientMutationId": SESSION + "-historical-" + before[:12],
                "refUpdates": [{"name": REF, "beforeOid": oid(before),
                                "afterOid": oid(after), "force": False}],
            }},
        })
        if q.get("errors"):
            message = "; ".join(str(e.get("message", "GraphQL error"))
                                for e in q["errors"])
            raise RemoteError(message.replace(self._token, "[redacted]")[:1000])
        require(isinstance(q.get("data"), dict)
                and q["data"].get("updateRefs") is not None,
                "GraphQL returned no ref update result")


class GitMirror:
    """An isolated native checkout.  No git push or write credential is used."""

    def __init__(self, directory):
        self.directory = Path(directory)
        require(not self.directory.exists(), "mirror destination already exists")
        self._run(["git", "clone", "--filter=blob:none", "--no-checkout",
                   "--depth=1", "--no-tags", "--single-branch", "--branch", BRANCH, REMOTE,
                   str(self.directory)], cwd=None)
        self.git("sparse-checkout", "init", "--cone")
        self.git("sparse-checkout", "set", ARCHIVE_DIR)
        self.git("checkout", "--quiet", BRANCH)

    def _run(self, args, cwd):
        env = os.environ.copy()
        # Native Git is used solely for reading the public repository.
        env.pop("GH_TOKEN", None)
        env.pop("GITHUB_TOKEN", None)
        env["GIT_TERMINAL_PROMPT"] = "0"
        try:
            p = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE, timeout=180)
        except (OSError, subprocess.TimeoutExpired):
            raise ArchiveError("native Git operation failed or timed out") from None
        if p.returncode:
            raise ArchiveError("native Git failed: " +
                               p.stderr.decode(errors="replace")[-2000:])
        return p.stdout

    def git(self, *args):
        return self._run(["git", *args], cwd=self.directory)

    def entry(self, path):
        raw = self.git("ls-tree", "-z", "--full-tree", "HEAD", "--", path)
        if not raw:
            return None
        parts = raw.rstrip(b"\0").split(b"\0")
        require(len(parts) == 1, "unexpected path expansion in native Git")
        meta, name = parts[0].split(b"\t", 1)
        require(name.decode() == path, "native Git returned a different path")
        mode, kind, value = meta.decode().split()
        return {"mode": mode, "type": kind, "sha": oid(value)}

    def pull(self):
        require(self.git("remote", "get-url", "origin").decode().strip() == REMOTE,
                "native mirror remote changed")
        require(self.git("symbolic-ref", "--short", "HEAD").decode().strip() == BRANCH,
                "native mirror branch changed")
        require(not self.git("status", "--porcelain", "--untracked-files=all"),
                "native mirror has local edits")
        # Required read-only native pull before each possible remote ref update.
        self.git("pull", "--rebase", "--no-autostash", "origin", BRANCH)
        require(not self.git("status", "--porcelain", "--untracked-files=all"),
                "native mirror changed during pull")
        pieces = ARCHIVE_DIR.split("/")
        for n in range(1, len(pieces) + 1):
            entry = self.entry("/".join(pieces[:n]))
            require(entry is None or (entry["type"] == "tree"
                    and entry["mode"] == "040000"), "archive ancestor is not a directory")
        return {
            "head": oid(self.git("rev-parse", "HEAD").decode().strip()),
            "tree": oid(self.git("rev-parse", "HEAD^{tree}").decode().strip()),
            "entries": {p: e for p in sorted(ALLOWED_PATHS)
                        if (e := self.entry(p)) is not None},
        }

    def read(self, entry, expected_size):
        if entry["type"] != "blob" or entry["mode"] != "100644":
            raise Collision("archive destination is not a regular file")
        size = int(self.git("cat-file", "-s", entry["sha"]).decode().strip())
        if size != expected_size:
            raise Collision("existing archive has a different byte length")
        data = self.git("cat-file", "blob", entry["sha"])
        require(len(data) == expected_size and git_blob_oid(data) == entry["sha"],
                "native blob read changed identity")
        return data


def prepare(api, mirror, initial, writer_sha256):
    require(re.fullmatch(r"[0-9a-f]{64}", writer_sha256), "invalid writer digest")
    desired = {}
    for a in APPROVED:
        entry = initial["entries"].get(a["path"])
        if entry is None:
            data = api.download(a)
        else:
            data = mirror.read(entry, a["size"])
        verify_archive(a, data)
        desired[a["path"]] = data
    desired[CHECKSUM_PATH] = "".join(
        a["sha256"] + "  " + a["name"] + ".zip\n"
        for a in sorted(APPROVED, key=lambda x: x["name"])
    ).encode()
    receipt = {
        "schema_version": 1, "session": SESSION, "repository": REPOSITORY,
        "ref": REF, "historical_run": HISTORICAL_RUN,
        "historical_head": HISTORICAL_HEAD, "historical_plan_sha256": HISTORICAL_PLAN,
        "writer_source_sha256": writer_sha256,
        "scope": "Exact ZIP persistence only; no new Lean or kernel execution",
        "artifacts": [dict(a, git_blob_oid=git_blob_oid(desired[a["path"]]))
                      for a in sorted(APPROVED, key=lambda x: x["name"])],
    }
    desired[RECEIPT_PATH] = json_bytes(receipt)
    require(set(desired) == ALLOWED_PATHS, "desired path set mismatch")
    return desired


def missing_paths(snapshot, desired):
    missing = []
    for path, data in desired.items():
        e = snapshot["entries"].get(path)
        if e is None:
            missing.append(path)
        elif (e["type"] != "blob" or e["mode"] != "100644"
              or e["sha"] != git_blob_oid(data)):
            raise Collision("existing destination differs: " + path)
    return missing


def persist(api, mirror, *, writer_sha256, publish=False, attempts=MAX_ATTEMPTS,
            pause=time.sleep):
    validate_constants()
    api.validate_repository()
    initial = mirror.pull()
    desired = prepare(api, mirror, initial, writer_sha256)
    missing = missing_paths(initial, desired)
    if not publish:
        return {"mode": "read-only-preflight", "head": initial["head"],
                "missing_paths": sorted(missing), "zip_count": len(APPROVED),
                "zip_bytes": sum(a["size"] for a in APPROVED)}
    uploaded = {}
    for attempt in range(attempts):
        current = mirror.pull()
        missing = missing_paths(current, desired)
        if not missing:
            return {"mode": "already-identical", "head": current["head"],
                    "zip_count": len(APPROVED)}
        if api.ref_head() != current["head"]:
            pause(min(0.25 * (attempt + 1), 2))
            continue
        for path in missing:
            if path not in uploaded:
                uploaded[path] = api.blob(desired[path])
        tree = api.tree(current["tree"], {p: uploaded[p] for p in missing})
        draft = api.commit(current["head"], tree)
        # Pull again immediately before the CAS.  No downloaded source is run.
        before_cas = mirror.pull()
        missing_now = missing_paths(before_cas, desired)
        if not missing_now:
            return {"mode": "already-identical", "head": before_cas["head"],
                    "zip_count": len(APPROVED)}
        if before_cas["head"] != current["head"]:
            pause(min(0.25 * (attempt + 1), 2))
            continue
        error = None
        try:
            api.cas(current["head"], draft)
        except RemoteError as exc:
            error = str(exc)
        # Success or an ambiguous HTTP/GraphQL result always gets a readback.
        after = mirror.pull()
        remaining = missing_paths(after, desired)
        if not remaining:
            return {"mode": "persisted" if error is None else "present-after-cas-error",
                    "parent": current["head"], "attempted_commit": draft,
                    "observed_head": after["head"],
                    "attempted_commit_is_observed_head": after["head"] == draft,
                    "zip_count": len(APPROVED), "attempts": attempt + 1}
        if after["head"] == current["head"]:
            if error:
                raise RemoteError("ref update was not observed: " + error)
            raise RemoteError("successful ref update was not visible in readback")
        pause(min(0.25 * (attempt + 1), 2))
    raise ArchiveError("concurrent-head retry budget exhausted; no forced update")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--publish", action="store_true",
                     help="allow the explicitly scoped remote Git writes")
    args = cli.parse_args()
    require(os.environ.get("GITHUB_ACTIONS") == "true", "requires GitHub Actions")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY,
            "wrong workflow repository")
    require(os.environ.get("GITHUB_REF") == REF, "wrong workflow branch")
    require(os.environ.get("GITHUB_EVENT_NAME") in ("push", "workflow_dispatch"),
            "unsupported workflow event")
    oid(os.environ.get("GITHUB_SHA"))
    token = os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN")
    require(isinstance(token, str) and bool(token), "GitHub token missing")
    source_digest = sha256(Path(__file__).read_bytes())
    with tempfile.TemporaryDirectory(prefix="e128-941d-historical-") as folder:
        mirror = GitMirror(Path(folder) / "mirror")
        report = persist(GitHub(token), mirror, writer_sha256=source_digest,
                         publish=args.publish)
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except ArchiveError as exc:
        print("Historical persistence failed: " + str(exc), file=__import__("sys").stderr)
        raise SystemExit(1)
