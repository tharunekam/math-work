"""Publish disjoint native primary-twelve checkpoints with Git fast-forward checks."""

import base64
import hashlib
import json
import os
from pathlib import Path
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

REPOSITORY = "tharunekam/math-work"
BRANCH = "research/math-fleet/w50"
PREFIX = "research/math-fleet/workers/w50/runs/20261204-erdos132/geometry/nineteen-nine/"
PACKET = Path(__file__).resolve().parents[2]
API = "https://api.github.com/repos/" + REPOSITORY
TOKEN = os.environ["GITHUB_TOKEN"]

if os.environ["GITHUB_REPOSITORY"] != REPOSITORY or os.environ["GITHUB_REF_NAME"] != BRANCH:
    raise RuntimeError("unexpected native checkpoint destination")


def digest(content):
    return hashlib.sha256(content).hexdigest()


def request(method, endpoint, value=None):
    data = None if value is None else json.dumps(value).encode()
    headers = {
        "Authorization": "Bearer " + TOKEN,
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
    }
    if data is not None:
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(API + endpoint, data=data, method=method, headers=headers)
    with urllib.request.urlopen(req, timeout=60) as response:
        body = response.read()
    return json.loads(body) if body else None


def optional_file(path, ref):
    endpoint = "/contents/" + urllib.parse.quote(path, safe="/")
    endpoint += "?ref=" + urllib.parse.quote(ref, safe="")
    try:
        record = request("GET", endpoint)
    except urllib.error.HTTPError as error:
        if error.code == 404:
            return None
        raise
    if record["encoding"] != "base64":
        raise RuntimeError("unexpected checkpoint encoding")
    return base64.b64decode(record["content"])


def head():
    return request("GET", "/git/ref/heads/" + BRANCH)["object"]["sha"]


def verify_sources():
    manifest = json.loads((Path(__file__).with_name("primary-twelve-source-d6cac516.json")).read_text())
    for record in manifest["files"]:
        actual = digest((PACKET / record["path"]).read_bytes())
        if actual != record["sha256"]:
            raise RuntimeError("source digest mismatch for " + record["path"])
    print(json.dumps({"source": manifest["source"], "verifiedFiles": len(manifest["files"])}), flush=True)


def initialize(directory, indices):
    verify_sources()
    observed = head()
    for index in indices:
        name = "primary-twelve-checkpoint-midpoint-" + str(index) + ".json"
        content = optional_file(PREFIX + name, observed)
        if content is not None:
            (directory / name).write_bytes(content)
    (directory / "initialization.json").write_text(json.dumps({
        "head": observed, "source": os.environ["GITHUB_SHA"], "indices": indices
    }) + "\n")
    print(json.dumps({"inputHead": observed, "indices": indices}), flush=True)


def retire_obsolete_runs():
    for run in [48238130819, 48236841414]:
        endpoint = "/actions/runs/" + str(run)
        record = request("GET", endpoint)
        if record["head_branch"] != BRANCH or record["path"] != ".github/workflows/w50-primary-twelve-rank-search.yml":
            raise RuntimeError("obsolete-run identity mismatch")
        if record["status"] in {"queued", "in_progress", "waiting", "pending"}:
            try:
                request("POST", endpoint + "/cancel", {})
            except urllib.error.HTTPError as error:
                if error.code != 409:
                    raise
            for attempt in range(40):
                current = request("GET", endpoint)
                if current["status"] == "completed":
                    break
                time.sleep(3)
            else:
                raise RuntimeError("obsolete primary-twelve run is still active")
            print(json.dumps({"retiredPrimaryTwelveRun": run}), flush=True)


def publish(directory):
    packet = json.loads((directory / "publish.json").read_text())
    files = []
    for record in packet["files"]:
        content = (directory / record.get("local", record["name"])).read_bytes()
        if digest(content) != record["after"]:
            raise RuntimeError("local checkpoint digest changed")
        files.append((record, content))
    for attempt in range(20):
        try:
            observed = head()
            changed = []
            for record, content in files:
                current = optional_file(PREFIX + record["name"], observed)
                actual = None if current is None else digest(current)
                if actual == record["after"]:
                    continue
                if actual != record["before"]:
                    raise RuntimeError("assigned checkpoint advanced outside this native shard")
                changed.append((record, content))
            if not changed:
                print(json.dumps({"checkpointCommit": observed, "alreadyPresent": True}), flush=True)
                return
            parent = request("GET", "/git/commits/" + observed)
            tree = request("POST", "/git/trees", {
                "base_tree": parent["tree"]["sha"],
                "tree": [{
                    "path": PREFIX + record["name"], "mode": "100644",
                    "type": "blob", "content": content.decode()
                } for record, content in changed],
            })
            if tree["sha"] == parent["tree"]["sha"]:
                print(json.dumps({"checkpointCommit": observed, "alreadyPresent": True}), flush=True)
                return
            commit = request("POST", "/git/commits", {
                "message": "W50 #132: checkpoint native cover-six primary forests (1 root sorry)",
                "tree": tree["sha"], "parents": [observed],
            })
            request("PATCH", "/git/refs/heads/" + BRANCH, {"sha": commit["sha"], "force": False})
            print(json.dumps({"checkpointCommit": commit["sha"], "files": len(changed)}), flush=True)
            return
        except urllib.error.HTTPError as error:
            if error.code not in {409, 422, 429, 500, 502, 503, 504}:
                raise
            print(json.dumps({"retry": attempt + 1, "httpStatus": error.code}), flush=True)
        except (urllib.error.URLError, TimeoutError):
            print(json.dumps({"retry": attempt + 1, "networkRetry": True}), flush=True)
        time.sleep(min(60, 2 + 3 * attempt))
    raise RuntimeError("native checkpoint publication exhausted its safe retries")


if __name__ == "__main__":
    mode = sys.argv[1]
    directory = Path(sys.argv[2]).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    if mode == "initialize":
        indices = [int(value) for value in sys.argv[3].split(",")]
        claims = json.loads(Path(__file__).with_name("primary-twelve-native-claims.json").read_text())
        if indices != claims["shards"][int(os.environ["SHARD"])]:
            raise RuntimeError("native shard does not match its disjoint assignment")
        initialize(directory, indices)
    elif mode == "publish":
        publish(directory)
    elif mode == "retire":
        retire_obsolete_runs()
    else:
        raise RuntimeError("unknown native checkpoint operation")
