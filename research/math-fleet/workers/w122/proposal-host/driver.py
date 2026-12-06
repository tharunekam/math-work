"""Renew this exact research assignment with the repository's original planner."""

import base64
import datetime
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request

REPO = "tharunekam/math-work"
TARGET = "lefttosolve:mo-511399"
FOLDER = "research/math-fleet/workers/w122/proposal-host"
REQUEST_BRANCH = "research/math-fleet/w122-claim10-20261205t2247"
CONTROL_PATH = "research/agent-operations/CONTROL.json"
LEGACY_PATH = "research/math-fleet/CONTROL.json"
MODERN = "agent-operations"
LEGACY = "math-fleet-control"
PIN = "542477b7681c3b2c082689038e4fd6d59bc5a66b"
CHECKSUM = "553edba88110f4e28feb4c7ada79ddaecb80ef83a627436b2394984aa6c4b776"
OWNER_DIGEST = "433ba23bc8f052270f892839724b36aa897a3929"
API = "https://api.github.com"

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise RuntimeError("Unexpected API redirect")

HTTP = urllib.request.build_opener(NoRedirect())

def api(path, data=None):
    payload = None if data is None else json.dumps(data).encode()
    request = urllib.request.Request(
        API + path,
        data=payload,
        headers={
            "Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
            "Accept": "application/vnd.github+json",
            "Content-Type": "application/json",
            "X-GitHub-Api-Version": "2022-11-28",
        },
    )
    with HTTP.open(request, timeout=30) as response:
        return json.load(response)

def repo_api(path):
    return api("/repos/" + REPO + "/" + path)

def read_head(ref):
    return repo_api("git/ref/heads/" + ref)["object"]["sha"]

def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def read(head, path):
    record = repo_api("contents/" + path + "?ref=" + head)
    raw = base64.b64decode(record["content"], validate=False)
    if blob(raw) != record["sha"]:
        raise RuntimeError("Git blob verification failed")
    return raw

def matching_heads(head, legacy_head):
    return read_head(MODERN) == head and read_head(LEGACY) == legacy_head

def timestamp():
    return datetime.datetime.now(datetime.timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")

def eligible(record):
    owner = record.get("run_id")
    return (
        isinstance(owner, str)
        and hashlib.sha1(owner.encode()).hexdigest() == OWNER_DIGEST
        and record.get("phase") == "work"
        and type(record.get("generation")) is int
        and record["generation"] >= 9
    )

def original_plan(planner, raw, previous, head, legacy_head, action):
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        inputs = {
            "agent_claims.py": planner,
            "modern.json": raw,
            "legacy.json": previous,
            "action.json": json.dumps(action).encode(),
        }
        for name, data in inputs.items():
            (root / name).write_bytes(data)
        result = subprocess.run(
            [
                sys.executable, "-I", "agent_claims.py",
                "--state", "modern.json", "--action", "action.json",
                "--head", head, "--blob", blob(raw),
                "--legacy-state", "legacy.json",
                "--legacy-head", legacy_head, "--legacy-blob", blob(previous),
            ],
            cwd=root,
            env={},
            stdin=subprocess.DEVNULL,
            capture_output=True,
            timeout=20,
        )
        if result.returncode:
            return None
        return json.loads(result.stdout)

def validate_plan(plan, action, raw, head, legacy_head):
    if (
        not plan
        or plan.get("status") != action["op"]
        or not plan.get("changed")
        or plan.get("task") != TARGET
        or plan.get("expected_head") != head
        or plan.get("expected_blob") != blob(raw)
        or plan.get("legacy_head") != legacy_head
    ):
        return None
    content = plan["content"].encode()
    if blob(content) != plan["new_blob"]:
        raise RuntimeError("Planner content digest mismatch")
    expected = json.loads(raw)
    record = expected["tasks"][TARGET]
    record["expires_at"] = plan["expires_at"]
    if action["op"] == "claim":
        record["generation"] += 1
    expected["revision"] += 1
    if json.loads(content) != expected or plan["generation"] != record["generation"]:
        raise RuntimeError("Planner changed an unrelated field")
    if plan["expires_at"] <= timestamp():
        return None
    return content

def commit_plan(head, content):
    mutation = """
    mutation($input: CreateCommitOnBranchInput!) {
      createCommitOnBranch(input: $input) {
        commit { oid parents(first: 1) { nodes { oid } } }
      }
    }
    """
    return api(
        "/graphql",
        {
            "query": mutation,
            "variables": {
                "input": {
                    "branch": {"repositoryNameWithOwner": REPO, "branchName": MODERN},
                    "expectedHeadOid": head,
                    "message": {"headline": "Renew W122 through the original task planner"},
                    "fileChanges": {
                        "additions": [{
                            "path": CONTROL_PATH,
                            "contents": base64.b64encode(content).decode(),
                        }],
                    },
                },
            },
        },
    )

def main():
    if (
        os.environ.get("GITHUB_REPOSITORY") != REPO
        or os.environ.get("GITHUB_REF") != "refs/heads/" + REQUEST_BRANCH
        or os.environ.get("GITHUB_EVENT_NAME") != "push"
        or json.loads(Path(FOLDER + "/request.json").read_text())["operation"] != "renew"
    ):
        raise RuntimeError("Unexpected execution context")
    planner = read(read_head("main"), "tools/agent_claims.py")
    if blob(planner) != PIN or hashlib.sha256(planner).hexdigest() != CHECKSUM:
        raise RuntimeError("Planner identity changed")
    for attempt in range(8):
        head, legacy_head = read_head(MODERN), read_head(LEGACY)
        raw, previous = read(head, CONTROL_PATH), read(legacy_head, LEGACY_PATH)
        state = json.loads(raw)
        record = state["tasks"].get(TARGET, {})
        if not eligible(record):
            print("W122_RENEWAL unavailable")
            return
        now = timestamp()
        active = bool(record.get("expires_at") and record["expires_at"] > now)
        action = {
            "task": "mo-511399",
            "track": "lefttosolve",
            "run_id": record["run_id"],
            "op": "heartbeat" if active else "claim",
            "now": now,
        }
        if active:
            action["generation"] = record["generation"]
        plan = original_plan(planner, raw, previous, head, legacy_head, action)
        content = validate_plan(plan, action, raw, head, legacy_head)
        if content is None:
            print("W122_RENEWAL unavailable")
            return
        if not matching_heads(head, legacy_head):
            time.sleep(1)
            continue
        response = commit_plan(head, content)
        if response.get("errors"):
            if read_head(MODERN) != head:
                time.sleep(1)
                continue
            raise RuntimeError("GitHub rejected the guarded registry commit")
        commit = response["data"]["createCommitOnBranch"]["commit"]
        if commit["parents"]["nodes"] != [{"oid": head}]:
            raise RuntimeError("Committed parent mismatch")
        committed = read(commit["oid"], CONTROL_PATH)
        if committed != content or blob(committed) != plan["new_blob"]:
            raise RuntimeError("Committed content mismatch")
        current = json.loads(read(read_head(MODERN), CONTROL_PATH))["tasks"].get(TARGET, {})
        if (
            eligible(current)
            and current["generation"] == plan["generation"]
            and current["expires_at"] == plan["expires_at"]
            and current["expires_at"] > timestamp()
        ):
            print("W122_RENEWAL " + json.dumps({"expires": current["expires_at"]}, separators=(",", ":")))
            return
        raise RuntimeError("Ownership readback changed")
    raise RuntimeError("Concurrent registry changes exhausted the short retry window")

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print("W122_RENEWAL failed " + type(error).__name__)
        sys.exit(1)
