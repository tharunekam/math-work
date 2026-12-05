"""Apply one explicit W51 transaction with the existing Rule 30 planner."""
import base64
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import types
from urllib.error import HTTPError, URLError
from urllib.request import Request


DRIVER_HASH = "f68275a3e5af2ed8b97900c8fe6a40101fc3ecd9c495e052df011d558c0af33d"
REQUEST_PATH = "research/math-fleet/workers/w51/host-apply/request.json"
MUTATION = """mutation($input:CreateCommitOnBranchInput!) {
  createCommitOnBranch(input:$input) {commit {oid parents(first:1){nodes{oid}}}}
}"""


def load_driver(path):
    raw = Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != DRIVER_HASH:
        raise ValueError("unreviewed proposal driver")
    driver = types.ModuleType("w51_original_driver")
    exec(compile(raw, str(path), "exec"), driver.__dict__)
    return driver


class GraphError(Exception):
    def __init__(self, reason):
        super().__init__(reason)
        self.reason = reason


def commit(reader, d, parent, raw, title):
    variables = {"input": {
        "branch": {"repositoryNameWithOwner": d.REPO, "refName": d.OPERATIONS[0]},
        "expectedHeadOid": parent, "message": {"headline": title},
        "fileChanges": {"additions": [{"path": d.OPERATIONS[1],
                                       "contents": base64.b64encode(raw).decode("ascii")}]}}}
    req = Request("https://api.github.com/graphql", method="POST",
                  headers={"Authorization": "Bearer " + reader.token,
                           "Content-Type": "application/json", "Accept": "application/json"},
                  data=json.dumps({"query": MUTATION, "variables": variables}).encode())
    try:
        with reader.opener.open(req, timeout=25) as resp:
            raw_response = resp.read(65537)
        if len(raw_response) > 65536:
            raise GraphError("uncertain")
        reply = json.loads(raw_response)
    except HTTPError as exc:
        raise GraphError("denied" if exc.code in {401, 403} else "uncertain") from exc
    except (URLError, TimeoutError, OSError, ValueError) as exc:
        raise GraphError("uncertain") from exc
    errors = reply.get("errors", [])
    if errors:
        if any(e.get("type") in {"FORBIDDEN", "UNAUTHORIZED", "RATE_LIMITED"} for e in errors):
            raise GraphError("denied")
        # Retry only a rejection specifically identifying the expected head.
        moved = all(re.search(r"expected.{0,100}(branch|head|ref)|(branch|head|ref).{0,100}expected",
                              str(e.get("message", "")), re.I) for e in errors)
        raise GraphError("head_rejected" if moved else "uncertain")
    try:
        node = reply["data"]["createCommitOnBranch"]["commit"]
        d.require(d.SHA.fullmatch(node["oid"]) and node["parents"]["nodes"] == [{"oid": parent}],
                  "unexpected mutation commit")
        return node["oid"]
    except (KeyError, TypeError, ValueError) as exc:
        raise GraphError("uncertain") from exc


def locate(reader, d, parent, title, expected_blob):
    """Resolve a lost mutation response through immutable exact-parent commits."""
    head = reader.head(d.OPERATIONS[0])
    if head == parent:
        return None
    history = reader.get("commits?sha=" + head + "&per_page=30")
    for entry in history:
        if ([p["sha"] for p in entry["parents"]] == [parent]
                and entry["commit"]["message"] == title):
            oid = entry["sha"]
            d.require(d.SHA.fullmatch(oid), "invalid recovered commit")
            if d.git_blob(reader.file(d.OPERATIONS[1], oid)) == expected_blob:
                return oid
    return None


def apply_request(d, reader, request, request_oid, emit, mutation=commit, now=None,
                  still_current=lambda: True):
    clock = now or (lambda: dt.datetime.now(dt.UTC))
    d.require(d.SHA.fullmatch(request_oid), "expected an immutable request commit")
    d.require(set(request) == {"apply", "request"} and request["apply"] is True,
              "explicit apply opt-in required")
    inner = request["request"]
    op, run_id, attempt = d.validate_request(inner, clock())
    title = f"W51 {op} {run_id} attempt {attempt} request {request_oid}"
    for replay in range(1, 5):
        receipt, candidate = d.evaluate(reader, inner, clock())
        receipt.update(request_commit=request_oid, local_attempt=replay)
        if candidate is None:
            emit(receipt)
            if receipt["decision"] == "snapshot_moved":
                continue
            return receipt
        raw = candidate["content"].encode("utf-8")
        parent, oldlegacy = receipt["expected_head"], receipt["legacy_head"]
        d.require(d.git_blob(raw) == receipt["new_blob"], "proposal bytes differ")
        if not still_current():
            receipt.update(decision="superseded_request")
            emit(receipt)
            return receipt
        if (reader.head(d.OPERATIONS[0]), reader.head(d.LEGACY[0])) != (parent, oldlegacy):
            emit(dict(receipt, decision="moved_before_compare_and_set"))
            continue
        try:
            oid = mutation(reader, d, parent, raw, title)
        except GraphError as err:
            oid = locate(reader, d, parent, title, receipt["new_blob"])
            if oid is None:
                receipt.update(decision=err.reason)
                emit(receipt)
                if err.reason == "head_rejected" and reader.head(d.OPERATIONS[0]) != parent:
                    continue
                return receipt
        committed = reader.file(d.OPERATIONS[1], oid)
        d.require(committed == raw and d.git_blob(committed) == receipt["new_blob"],
                  "committed bytes differ from original proposal")
        ops_after = reader.head(d.OPERATIONS[0])
        legacy_after = reader.head(d.LEGACY[0])
        current_raw = reader.file(d.OPERATIONS[1], ops_after)
        legacy_raw = reader.file(d.LEGACY[1], legacy_after)
        current = json.loads(current_raw)["tasks"].get(d.KEY)
        legacy = json.loads(legacy_raw)["targets"].get(d.TARGET) or {}
        expiry = (legacy.get("lease") or {}).get("expires_at")
        legacy_clear = ((expiry is None or dt.datetime.fromisoformat(expiry) <= clock())
                        and (legacy.get("record") or {}).get("stage") != "accepted"
                        and (legacy.get("publish_intent") or {}).get("state") != "authorized")
        modern_matches = current == json.loads(raw)["tasks"][d.KEY]
        receipt.update(commit=oid, modern_after=ops_after, legacy_after=legacy_after,
                       modern_blob_after=d.git_blob(current_raw), legacy_blob_after=d.git_blob(legacy_raw),
                       legacy_clear=legacy_clear, current_task_matches=modern_matches,
                       decision="applied" if legacy_clear and modern_matches else "applied_then_changed")
        emit(receipt)
        return receipt
    result = {"decision": "concurrent_changes", "op": op, "run_id": run_id, "request_commit": request_oid}
    emit(result)
    return result


def main():
    d = load_driver(sys.argv[1])
    env = os.environ
    d.require(env["GITHUB_REPOSITORY"] == d.REPO and env["GITHUB_EVENT_NAME"] == "push"
              and env["GITHUB_REF"] == "refs/heads/" + d.BRANCH and env["GITHUB_RUN_ATTEMPT"] == "1",
              "requires the first run of an explicit W51 request push")
    oid = env["GITHUB_SHA"]
    d.require(d.SHA.fullmatch(oid), "invalid request commit")
    reader = d.PublicRepoReader(env["GITHUB_TOKEN"])
    request_bytes = reader.file(REQUEST_PATH, oid)
    d.require(len(request_bytes) <= 4096, "oversized request")
    request = json.loads(request_bytes)
    def emit(receipt):
        result = dict(receipt, github_run=env["GITHUB_RUN_ID"], github_attempt=env["GITHUB_RUN_ATTEMPT"])
        print(json.dumps(result, sort_keys=True), flush=True)
    def still_current():
        return reader.file(REQUEST_PATH, reader.head(d.BRANCH)) == request_bytes
    result = apply_request(d, reader, request, oid, emit, still_current=still_current)
    if result["decision"] not in {"applied", "planner_no_change"}:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
