"""Read-only, exact-task successor proposal. Run only in the math-work W53 workflow."""
import base64
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from urllib.parse import quote
from urllib.request import HTTPRedirectHandler, Request, build_opener

REPO = "tharunekam/math-work"
BRANCH = "research/math-fleet/w53"
HOST = "research/math-fleet/workers/w53/continuation-host"
TARGET = "oeis-a087597"
KEY = "lefttosolve:" + TARGET
OPERATIONS = ("agent-operations", "research/agent-operations/CONTROL.json")
LEGACY = ("math-fleet-control", "research/math-fleet/CONTROL.json")
PLANNER_COMMIT = "047874c11b53f96af6dcd47ed2db78937985812c"
PLANNER = "64238cfd456f6017c3e78dbf0747b44ac0cb435d"
PLANNER_SHA256 = "9afc5a4da293ce4d7ab1b859d05991da5ae164ac2262a898f2a2242767d0d03c"
MAX_BYTES = 4 * 1024 * 1024
SHA = re.compile(r"[0-9a-f]{40}")
RUN = re.compile(r"w53-hourly-a087597-(\d{8}t\d{6}z)", re.ASCII)


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def git_blob(raw):
    return hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()


def utc(value):
    return value.isoformat().replace("+00:00", "Z")


def validate_request(request, now):
    require(isinstance(request, dict) and "run_id" in request, "missing successor run identity")
    op = request.get("op", "claim")
    attempt = request.get("attempt", 1)
    require(type(attempt) is int and 1 <= attempt <= 2147483647,
            "attempt must be a positive 32-bit integer")
    run_id = request["run_id"]
    require(isinstance(run_id, str), "invalid successor run identity")
    match = RUN.fullmatch(run_id)
    require(match, "expected a new timestamped W53 hourly successor identity")
    started = dt.datetime.strptime(match[1], "%Y%m%dt%H%M%Sz").replace(tzinfo=dt.UTC)
    require(started <= now, "scheduled start is in the future")
    if op == "claim":
        require(set(request) <= {"op", "run_id", "attempt"}, "unexpected claim input")
        require(now - started < dt.timedelta(hours=1), "scheduled start belongs to an earlier hour")
    else:
        require(op in ("heartbeat", "release") and "generation" in request
                and set(request) <= {"op", "run_id", "generation", "checkpoint", "attempt"},
                "expected an exact-generation successor heartbeat or release")
        require(type(request["generation"]) is int and request["generation"] >= 3,
                "maintenance is restricted to successor generations from three onward")
        if "checkpoint" in request:
            cp = request["checkpoint"]
            require(isinstance(cp, dict) and set(cp) == {"commit", "path"}
                    and isinstance(cp["commit"], str) and SHA.fullmatch(cp["commit"])
                    and isinstance(cp["path"], str)
                    and cp["path"].startswith("research/math-fleet/workers/w53/")
                    and all(re.fullmatch(r"[A-Za-z0-9._-]+", part) and part not in (".", "..")
                            for part in cp["path"].split("/")), "expected an immutable W53 checkpoint")
    return op, run_id, attempt


class NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise ValueError("unexpected GitHub API redirect")


class PublicRepoReader:
    def __init__(self, token):
        self.token = token
        self.opener = build_opener(NoRedirect())

    def get(self, path):
        request = Request("https://api.github.com/repos/" + REPO + "/" + path, method="GET",
                          headers={"Authorization": "Bearer " + self.token,
                                   "Accept": "application/vnd.github+json",
                                   "X-GitHub-Api-Version": "2022-11-28"})
        with self.opener.open(request, timeout=25) as response:
            require(response.status == 200, "unexpected GitHub response")
            raw = response.read(MAX_BYTES + 1)
        require(len(raw) <= MAX_BYTES, "GitHub response exceeds limit")
        return json.loads(raw)

    def head(self, ref):
        item = self.get("git/ref/heads/" + quote(ref, safe="/"))
        require(item["ref"] == "refs/heads/" + ref and item["object"]["type"] == "commit",
                "unexpected branch response")
        oid = item["object"]["sha"]
        require(SHA.fullmatch(oid), "invalid branch head")
        return oid

    def file(self, path, head):
        require(SHA.fullmatch(head), "an immutable commit is required")
        item = self.get("contents/" + quote(path, safe="/") + "?ref=" + head)
        require(item["type"] == "file" and item["path"] == path and item["encoding"] == "base64",
                "expected a base64 file at the exact path")
        raw = base64.b64decode("".join(item["content"].splitlines()), validate=True)
        require(item["size"] == len(raw) and item["sha"] == git_blob(raw), "Git blob mismatch")
        return raw


def original(planner, state, legacy, action, head, legacy_head):
    require(git_blob(planner) == PLANNER and hashlib.sha256(planner).hexdigest() == PLANNER_SHA256,
            "original planner differs from the reviewed main blob")
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        for name, raw in (("agent_claims.py", planner), ("modern.json", state),
                          ("legacy.json", legacy), ("action.json", json.dumps(action).encode())):
            (root / name).write_bytes(raw)
        result = subprocess.run(
            [sys.executable, "-I", "agent_claims.py", "--state", "modern.json", "--action",
             "action.json", "--head", head, "--blob", git_blob(state), "--legacy-state",
             "legacy.json", "--legacy-head", legacy_head, "--legacy-blob", git_blob(legacy)],
            cwd=root, env={}, stdin=subprocess.DEVNULL, capture_output=True, timeout=15, check=True)
    require(len(result.stdout) <= MAX_BYTES, "planner response exceeds limit")
    parsed = json.loads(result.stdout)
    require(proposal_bytes(parsed) == result.stdout, "unexpected original planner encoding")
    return parsed


def proposal_bytes(proposal):
    # Match the original CLI's stdout, including its trailing newline and Unicode escapes.
    return (json.dumps(proposal, indent=2) + "\n").encode()


def log_proposal(data, digest):
    width = 1536
    chunks = (len(data) + width - 1) // width
    print(f"W53_SUCCESSOR_BEGIN {digest} {len(data)} {chunks}")
    for i in range(chunks):
        encoded = base64.b64encode(data[i * width:(i + 1) * width]).decode("ascii")
        print(f"W53_SUCCESSOR_CHUNK {i + 1} {encoded}")
    print(f"W53_SUCCESSOR_END {digest}")


def evaluate(reader, request, now):
    op, run_id, attempt = validate_request(request, now)
    ops, legacy_head = reader.head(OPERATIONS[0]), reader.head(LEGACY[0])
    state, legacy = reader.file(OPERATIONS[1], ops), reader.file(LEGACY[1], legacy_head)
    rows = json.loads(state)
    row = rows["tasks"].get(KEY)
    receipt = {"task": KEY, "op": op, "run_id": run_id, "attempt": attempt, "now": utc(now), "expected_head": ops,
               "expected_blob": git_blob(state), "legacy_head": legacy_head,
               "legacy_blob": git_blob(legacy), "planner_blob": PLANNER}
    proposal = None
    if row is None:
        receipt["decision"] = "existing_task_missing"
    elif row["phase"] != "work":
        receipt.update(decision="task_not_in_research", phase=row["phase"])
    elif op == "claim" and (type(row["generation"]) is not int or row["generation"] < 2):
        receipt["decision"] = "predecessor_generation_below_two_or_invalid"
    elif op == "claim" and any(item.get("run_id") == run_id for item in rows["tasks"].values()):
        receipt["decision"] = "identity_already_recorded"
    elif op != "claim" and (row["generation"] != request["generation"] or row["run_id"] != run_id
                            or row["expires_at"] is None or dt.datetime.fromisoformat(row["expires_at"]) <= now):
        receipt["decision"] = "successor_does_not_hold_live_generation"
    else:
        source = reader.file("tools/agent_claims.py", PLANNER_COMMIT)
        action = {"op": op, "track": "lefttosolve", "task": TARGET,
                  "run_id": run_id, "now": utc(now)}
        if op != "claim":
            action["generation"] = request["generation"]
            if "checkpoint" in request:
                action["checkpoint"] = request["checkpoint"]
        candidate = original(source, state, legacy, action, ops, legacy_head)
        require(candidate["expected_head"] == ops and candidate["expected_blob"] == git_blob(state)
                and candidate["legacy_head"] == legacy_head and candidate["task"] == KEY,
                "planner returned unexpected scope")
        receipt["planner_status"] = candidate["status"]
        if candidate["changed"] is False:
            require("content" not in candidate, "unexpected replacement in no-change response")
            receipt["decision"] = "planner_no_change"
            receipt["original_no_change"] = candidate
        else:
            require(candidate["changed"] is True and candidate["status"] == op,
                    "unexpected original operation")
            target = json.loads(legacy)["targets"].get(TARGET) or {}
            legacy_expiry = (target.get("lease") or {}).get("expires_at")
            require(legacy_expiry is None or dt.datetime.fromisoformat(legacy_expiry) <= now,
                    "a live legacy claim still exists")
            require((target.get("record") or {}).get("stage") != "accepted" and
                    (target.get("publish_intent") or {}).get("state") != "authorized",
                    "legacy acceptance or active publication intent")
            if op == "claim":
                require(row["expires_at"] is None or dt.datetime.fromisoformat(row["expires_at"]) <= now,
                        "a live modern claim still exists")
                row.update(run_id=run_id, generation=row["generation"] + 1)
            elif "checkpoint" in request:
                cp = request["checkpoint"]
                receipt["checkpoint_blob"] = git_blob(reader.file(cp["path"], cp["commit"]))
                row["checkpoint"] = cp
            expiry = None if op == "release" else utc(now + dt.timedelta(minutes=90))
            generation = row["generation"]
            rows["revision"] += 1
            row["expires_at"] = expiry
            content = candidate["content"].encode()
            require(json.loads(content) == rows and git_blob(content) == candidate["new_blob"] and
                    candidate["run_id"] == run_id and candidate["generation"] == generation and
                    candidate["revision"] == rows["revision"] and candidate["phase"] == "work" and
                    candidate["expires_at"] == expiry and candidate["checkpoint"] == row["checkpoint"],
                    "unexpected changes to the original task, checkpoint, or registry")
            receipt.update(decision="proposal_only", new_blob=candidate["new_blob"],
                           generation=generation, expires_at=expiry)
            proposal = candidate
    # This check is advisory. The writer still has to read both heads again immediately before CAS.
    if (reader.head(OPERATIONS[0]), reader.head(LEGACY[0])) != (ops, legacy_head):
        receipt["decision"] = "snapshot_moved"
        for key in ("new_blob", "generation", "expires_at", "checkpoint_blob"):
            receipt.pop(key, None)
        proposal = None
    return receipt, proposal


def main():
    env = os.environ
    require(env["GITHUB_REPOSITORY"] == REPO and env["GITHUB_REF"] == "refs/heads/" + BRANCH,
            "the exact math-work W53 branch is required")
    reader = PublicRepoReader(env["GITHUB_TOKEN"])
    if env["GITHUB_EVENT_NAME"] == "push":
        request = json.loads(reader.file(HOST + "/request.json", env["GITHUB_SHA"]))
    else:
        require(env["GITHUB_EVENT_NAME"] == "workflow_dispatch", "unexpected workflow event")
        request = json.loads(env["REQUEST_JSON"])
    receipt, proposal = evaluate(reader, request, dt.datetime.now(dt.UTC))
    out = Path(env["RUNNER_TEMP"]) / "w53-successor-proposal"
    out.mkdir(mode=0o700)  # never reuse artifacts left by another attempt
    if proposal is not None:
        data = proposal_bytes(proposal)
        (out / "proposal.json").write_bytes(data)
        receipt["proposal_sha256"] = hashlib.sha256(data).hexdigest()
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, sort_keys=True))
    if proposal is not None:
        log_proposal(data, receipt["proposal_sha256"])


if __name__ == "__main__":
    main()
