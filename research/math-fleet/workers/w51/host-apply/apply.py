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
RESPONSE_LIMIT = 1024 * 1024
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
    def __init__(self, reason, status=None, code=None, message=None):
        super().__init__(reason)
        self.reason = reason
        self.provider = {"http_status": status, "graphql_code": code, "message": message}


def public_problem(problem):
    fields = {"input", "branch", "branchName", "refName", "repositoryNameWithOwner", "id",
              "expectedHeadOid", "fileChanges", "additions", "contents", "path", "message", "headline"}
    path = problem.get("path")
    if not isinstance(path, list) or not 1 <= len(path) <= 8:
        return None
    safe = []
    for item in path:
        if isinstance(item, str) and item in fields:
            safe.append(item)
        elif type(item) is int and item >= 0:
            safe.append("[]")
        else:
            return None
    explanation = str(problem.get("explanation", ""))[:512].lower()
    if "not defined" in explanation or "not a field" in explanation:
        cause = "undefined field"
    elif "null" in explanation or "required" in explanation:
        cause = "required value missing"
    elif "base64" in explanation:
        cause = "invalid base64"
    else:
        cause = "invalid input value"
    return ".".join(safe) + " (" + cause + ")"


def provider_error(status, reply):
    """Classify provider diagnostics into fixed public phrases without echoing response text."""
    errors = reply.get("errors") if isinstance(reply, dict) else None
    if not isinstance(errors, list) or not errors:
        errors = [reply]
    errors = [e for e in errors if isinstance(e, dict)]
    denied_codes = {"FORBIDDEN", "UNAUTHORIZED", "RATE_LIMITED"}
    known_codes = denied_codes | {"BAD_USER_INPUT", "CONFLICT", "UNPROCESSABLE", "STALE_DATA",
                                  "VALIDATION_FAILED", "GRAPHQL_VALIDATION_FAILED", "NOT_FOUND",
                                  "INTERNAL", "SERVICE_UNAVAILABLE", "UNDEFINEDFIELD"}
    codes, summaries, stale, problems = set(), [], [], set()
    denied = status in {401, 403, 429}
    for error in errors:
        extra = error.get("extensions") or {}
        if isinstance(extra, dict) and isinstance(extra.get("problems"), list):
            for item in extra["problems"][:8]:
                if isinstance(item, dict) and (safe := public_problem(item)):
                    problems.add(safe)
        code = str(error.get("type") or (extra.get("code") if isinstance(extra, dict) else "") or "").upper()
        if code:
            codes.add(code if code in known_codes else "OTHER")
        msg = str(error.get("message", ""))[:2048].lower()
        denied_here = code in denied_codes or re.search(
            r"permission|forbidden|unauthori[sz]ed|not accessible|protected branch|branch protection|"
            r"protected ref|repository rule|ruleset|push restriction|required status check|required pull request|"
            r"required review|write access|cannot push|signed commits|repository policy|rate limit", msg)
        parent_moved = code == "STALE_DATA" or re.search(
            r"expected.{0,90}(head|branch|ref).{0,120}(point|current|was|changed|match)|"
            r"(head|branch|ref).{0,90}(changed|advanced|does not match|is at).{0,90}expected|"
            r"expectedheadoid.{0,80}(mismatch|does not match|out.of.date)|"
            r"expected.{0,60}to (?:be |match )?(?:the )?current (?:head|oid)", msg)
        stale.append(bool(parent_moved))
        denied = denied or bool(denied_here)
        if denied_here:
            summary = "Authorization, repository rule or rate limit rejected the write"
        elif parent_moved:
            summary = "Provider rejected an outdated reference"
        elif "user-agent" in msg or "user agent" in msg:
            summary = "Provider rejected the HTTP user agent"
        elif "schema" in msg or "field" in msg or "variable" in msg or "argument" in msg:
            summary = "GraphQL schema or input validation failed"
        elif "not found" in msg or "resolve to" in msg:
            summary = "Provider could not resolve the requested object"
        elif "too large" in msg or "size" in msg:
            summary = "Provider reported a size limit"
        elif "ref" in msg or "branch" in msg:
            summary = "Provider reported a branch or reference error"
        elif "commit" in msg or "file" in msg:
            summary = "Provider reported a commit or file error"
        else:
            summary = "Unrecognized provider rejection"
        if summary not in summaries:
            summaries.append(summary)
    stale_rejection = stale and all(stale) and status is not None and status < 500
    reason = "denied" if denied else "head_rejected" if stale_rejection else "uncertain"
    failure = GraphError(reason, status, ",".join(sorted(codes)) or None,
                         ". ".join(summaries) or "Provider returned no structured diagnostic")
    if problems:
        failure.provider["input_problems"] = sorted(problems)[:8]
    return failure


def read_reply(response, status):
    raw = response.read(RESPONSE_LIMIT + 1)
    mime = (getattr(response, "headers", None) or {}).get("Content-Type", "").split(";")[0].strip().lower()
    if mime == "text/html" or raw.lstrip()[:16].lower().startswith((b"<!doctype html", b"<html")):
        failure = GraphError("denied" if status in {401, 403, 429} else "uncertain", status,
                             message="Provider returned an HTML response")
        failure.provider["content_type"] = "text/html"
        raise failure
    if len(raw) > RESPONSE_LIMIT:
        raise GraphError("denied" if status in {401, 403, 429} else "uncertain", status,
                         message="Response exceeded the one MiB limit")
    try:
        return json.loads(raw)
    except (ValueError, RecursionError) as exc:
        raise GraphError("denied" if status in {401, 403, 429} else "uncertain", status,
                         message="Response was not readable bounded JSON") from exc


def commit(reader, d, parent, raw, title):
    variables = {"input": {
        "branch": {"repositoryNameWithOwner": d.REPO, "branchName": d.OPERATIONS[0]},
        "expectedHeadOid": parent, "message": {"headline": title},
        "fileChanges": {"additions": [{"path": d.OPERATIONS[1],
                                       "contents": base64.b64encode(raw).decode("ascii")}]}}}
    req = Request("https://api.github.com/graphql", method="POST",
                  headers={"Authorization": "Bearer " + reader.token,
                           "Content-Type": "application/json", "Accept": "application/json"},
                  data=json.dumps({"query": MUTATION, "variables": variables}).encode())
    status = None
    try:
        with reader.opener.open(req, timeout=25) as resp:
            status = getattr(resp, "status", 200)
            reply = read_reply(resp, status)
    except HTTPError as exc:
        with exc:
            raise provider_error(exc.code, read_reply(exc, exc.code)) from exc
    except (URLError, TimeoutError, OSError, ValueError) as exc:
        raise GraphError("uncertain", status, message="Transport error or unreadable JSON response") from exc
    if not isinstance(reply, dict) or reply.get("errors"):
        raise provider_error(status, reply)
    try:
        node = reply["data"]["createCommitOnBranch"]["commit"]
        d.require(d.SHA.fullmatch(node["oid"]) and node["parents"]["nodes"] == [{"oid": parent}],
                  "unexpected mutation commit")
        return node["oid"]
    except (KeyError, TypeError, ValueError) as exc:
        raise GraphError("uncertain", status, message="Response did not identify the expected commit and parent") from exc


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
            receipt["provider"] = err.provider
            oid = locate(reader, d, parent, title, receipt["new_blob"])
            if oid is None:
                current = reader.head(d.OPERATIONS[0])
                reason = "uncertain" if err.reason == "head_rejected" and current == parent else err.reason
                receipt.update(decision=reason, observed_head=current)
                emit(receipt)
                if reason == "head_rejected":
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
