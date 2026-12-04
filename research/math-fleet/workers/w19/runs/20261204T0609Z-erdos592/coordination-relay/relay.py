"""Single-task, expected-parent lease relay for tharunekam/math-work."""
import base64
import datetime as dt
import hashlib
import http.client
import json
import os
from pathlib import Path
import re
import sys
import urllib.error
import urllib.parse
import urllib.request

REPOSITORY = "tharunekam/math-work"
INBOX = "research/math-fleet-relay/w19"
REQUEST = "research/math-fleet-relay/w19/request.json"
OPS = "agent-operations"
LEGACY = "math-fleet-control"
WORKER = "research/math-fleet/w19"
CONTROL = "research/agent-operations/CONTROL.json"
OLD_CONTROL = "research/math-fleet/CONTROL.json"
PLANNER_PATH = "tools/agent_claims.py"
PLANNER_HEAD = "bec2c5c2cc23761a75c3c47f86fb9986a6408dc0"
PLANNER_BLOB = "64238cfd456f6017c3e78dbf0747b44ac0cb435d"
PLANNER_SHA256 = "9afc5a4da293ce4d7ab1b859d05991da5ae164ac2262a898f2a2242767d0d03c"
TASK = "Erdos592.erdos_592"
KEY = "lefttosolve:" + TASK
SHA = re.compile(r"[0-9a-f]{40}")
RUN = re.compile(r"w19-[a-z0-9]+(?:[.-][a-z0-9]+)*")
MAX_BLOB = 4 * 1024 * 1024
MAX_RESPONSE = 8 * 1024 * 1024
MAX_AGE = dt.timedelta(minutes=30)
MAX_ATTEMPTS = 5


class Refusal(Exception):
    """Message is safe to include in the public artifact."""


class TransportError(Refusal):
    """A failed mutation may already have reached the remote."""


def require(ok, message):
    if not ok:
        raise Refusal(message)


def oid(value):
    require(isinstance(value, str) and SHA.fullmatch(value), "invalid Git object ID")
    return value


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def utc():
    return dt.datetime.now(dt.UTC)


def timestamp(t):
    return t.astimezone(dt.UTC).isoformat(timespec="seconds").replace("+00:00", "Z")


def unique_object(pairs):
    out = {}
    for k, v in pairs:
        require(k not in out, "duplicate JSON field")
        out[k] = v
    return out


def request(raw):
    require(0 < len(raw) <= 2048, "request exceeds 2048 bytes or is empty")
    try:
        r = json.loads(raw, object_pairs_hook=unique_object)
    except (UnicodeError, ValueError, RecursionError) as e:
        raise Refusal("invalid request JSON") from e
    require(isinstance(r, dict) and {"op", "run_id"} <= r.keys() <=
            {"op", "run_id", "generation", "checkpoint"}, "unknown or missing request fields")
    require(r["op"] in ("claim", "diagnostic", "heartbeat", "release"), "unsupported operation")
    require(isinstance(r["run_id"], str) and len(r["run_id"]) <= 80
            and RUN.fullmatch(r["run_id"]), "invalid worker run ID")
    if r["op"] in ("heartbeat", "release"):
        require(type(r.get("generation")) is int and 1 <= r["generation"] <= 2**31-1,
                "heartbeat and release require a positive integer generation")
    else:
        require("generation" not in r and "checkpoint" not in r,
                "claim and diagnostic accept only op and run_id")
    if "checkpoint" in r:
        c = r["checkpoint"]
        require(type(c) is dict and set(c) == {"commit", "path"}, "invalid checkpoint fields")
        oid(c["commit"])
        path = c["path"]
        require(isinstance(path, str) and len(path) <= 320 and
                path.startswith("research/math-fleet/workers/w19/") and
                all(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9._-]*", s) for s in path.split("/")),
                "invalid worker checkpoint path")
    return r


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class GitHub:
    """The only mutation creates one child commit containing one fixed file."""
    def __init__(self, token):
        require(bool(token), "missing GitHub token")
        self.token = token
        self.opener = urllib.request.build_opener(NoRedirect)

    def http(self, path, payload=None):
        body = None if payload is None else json.dumps(payload).encode()
        headers = {"Authorization": "Bearer " + self.token, "Accept": "application/vnd.github+json",
                   "User-Agent": "w19-lease-relay", "X-GitHub-Api-Version": "2022-11-28"}
        if body is not None:
            headers["Content-Type"] = "application/json"
        req = urllib.request.Request("https://api.github.com" + path, data=body, headers=headers)
        try:
            with self.opener.open(req, timeout=25) as resp:
                raw = resp.read(MAX_RESPONSE + 1)
            require(len(raw) <= MAX_RESPONSE, "GitHub response exceeds bound")
            return json.loads(raw)
        except urllib.error.HTTPError as e:
            raise TransportError(f"GitHub HTTP {e.code}") from None
        except (OSError, ValueError, RecursionError, EOFError, http.client.HTTPException) as e:
            raise TransportError("GitHub transport or response failure") from e

    def rest(self, suffix):
        return self.http("/repos/" + REPOSITORY + suffix)

    def head(self, branch):
        row = self.rest("/git/ref/heads/" + urllib.parse.quote(branch, safe="/"))
        require(row["ref"] == "refs/heads/" + branch and row["object"]["type"] == "commit",
                "unexpected branch ref")
        return oid(row["object"]["sha"])

    def file(self, head, path, limit=MAX_BLOB):
        key = urllib.parse.quote(path, safe="/")
        meta = self.rest("/contents/" + key + "?ref=" + oid(head))
        require(meta.get("path") == path and meta.get("type") == "file" and 0 <= meta["size"] <= limit,
                "invalid file at immutable commit")
        blob = oid(meta["sha"])
        data = meta if meta.get("encoding") == "base64" else self.rest("/git/blobs/" + blob)
        require(data.get("encoding") == "base64" and data.get("sha") == blob, "unexpected blob encoding")
        raw = base64.b64decode("".join(data["content"].split()), validate=True)
        require(len(raw) == meta["size"] and git_blob(raw) == blob, "Git blob hash mismatch")
        return blob, raw

    def commit(self, commit):
        row = self.rest("/git/commits/" + oid(commit))
        require(row["sha"] == commit, "commit lookup mismatch")
        return row

    def reachable(self, earlier, later):
        if earlier == later:
            return True
        row = self.rest("/compare/" + oid(earlier) + "..." + oid(later) + "?per_page=1")
        return row["status"] in ("ahead", "identical") and row["merge_base_commit"]["sha"] == earlier

    def prior(self, head, marker, since):
        # Immutable head and a fixed time window include all server-created commits
        # by this request. On pagination overflow, fail closed rather than guessing.
        for page in range(1, 6):
            query = urllib.parse.urlencode({"sha": oid(head), "path": CONTROL, "since": timestamp(since),
                                            "per_page": 100, "page": page})
            rows = self.rest("/commits?" + query)
            for row in rows:
                if row["commit"]["message"].splitlines()[-1:] == [marker]:
                    return oid(row["sha"])
            if len(rows) < 100:
                return None
        raise Refusal("operations history exceeded reconciliation limit")

    def append(self, parent, content, op, message):
        query = """mutation($i:CreateCommitOnBranchInput!){
          createCommitOnBranch(input:$i){commit{oid}}}"""
        values = {"branch": {"repositoryNameWithOwner": REPOSITORY, "branchName": OPS},
                  "expectedHeadOid": oid(parent), "message": {"headline": "w19: " + op + " Erdős 592 lease",
                                                             "body": message},
                  "fileChanges": {"additions": [{"path": CONTROL,
                       "contents": base64.b64encode(content).decode("ascii")}]}}
        out = self.http("/graphql", {"query": query, "variables": {"i": values}})
        if not isinstance(out, dict) or out.get("errors"):
            raise TransportError("GitHub rejected or could not confirm the expected-parent commit")
        try:
            return oid(out["data"]["createCommitOnBranch"]["commit"]["oid"])
        except (TypeError, KeyError, Refusal) as e:
            raise TransportError("missing mutation commit OID") from e


def planner(repo, receipt):
    main = repo.head("main")
    live_blob, _ = repo.file(main, PLANNER_PATH)
    blob, src = repo.file(PLANNER_HEAD, PLANNER_PATH)
    receipt["planner"] = {"pinned_main_commit": PLANNER_HEAD, "observed_main_commit": main,
                          "current_main_blob": live_blob, "pinned_blob": blob,
                          "source_sha256": hashlib.sha256(src).hexdigest()}
    require(live_blob == blob == PLANNER_BLOB and git_blob(src) == PLANNER_BLOB and
            receipt["planner"]["source_sha256"] == PLANNER_SHA256, "published main planner pin mismatch")
    scope = {"__name__": "w19_pinned_planner"}
    exec(compile(src, PLANNER_PATH, "exec"), scope)
    return scope["plan"]


def checked_delta(raw, decision, action):
    before = json.loads(raw)
    content = decision["content"].encode()
    after = json.loads(content)
    require(git_blob(content) == decision["new_blob"] and len(content) <= MAX_BLOB,
            "invalid planner output blob")
    require(decision["task"] == KEY and decision["status"] == action["op"], "unexpected planner action")
    require(after["revision"] == before["revision"] + 1 == decision["revision"], "invalid registry revision")
    record = after["tasks"][KEY]
    require(all(record[k] == decision[k] for k in ("run_id", "generation", "phase", "checkpoint", "expires_at"))
            and record["run_id"] == action["run_id"], "unexpected planned ownership")
    expected = dict(before, revision=after["revision"], tasks={**before["tasks"], KEY: record})
    require(expected == after, "planner modified another task or registry field")
    return content


def check_checkpoint(repo, checkpoint):
    head = repo.head(WORKER)
    require(repo.reachable(checkpoint["commit"], head), "checkpoint is not on the worker history")
    blob, _ = repo.file(checkpoint["commit"], checkpoint["path"])
    return {"worker_head": head, "checkpoint_blob": blob}


def message_for(legacy, time, marker):
    return f"W19-Legacy-Head: {legacy}\nW19-Plan-Time: {time}\n{marker}"


def confirm_history(repo, commit, marker, r, plan):
    row = repo.commit(commit)
    lines = row["message"].splitlines()
    require(len(row["parents"]) == 1 and len(lines) == 5 and
            lines[0] == f"w19: {r['op']} Erdős 592 lease" and lines[1] == "" and
            lines[2].startswith("W19-Legacy-Head: ") and lines[3].startswith("W19-Plan-Time: ") and
            lines[4] == marker, "historical request marker lacks the relay envelope")
    parent = oid(row["parents"][0]["sha"])
    legacy = oid(lines[2].removeprefix("W19-Legacy-Head: "))
    time = lines[3].removeprefix("W19-Plan-Time: ")
    require(re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z", time),
            "invalid historical planning time")
    ob, raw = repo.file(parent, CONTROL)
    lb, old = repo.file(legacy, OLD_CONTROL)
    action = dict(r, track="lefttosolve", task=TASK, now=time)
    dec = plan(raw, action, parent, ob, legacy_raw=old, legacy_head=legacy, legacy_blob=lb)
    require(dec["changed"], "historical request did not authorize a change")
    checked_delta(raw, dec, action)
    return {"operations_head": parent, "operations_blob": ob, "legacy_head": legacy,
            "legacy_blob": lb, "action": action, "planner_decision": dec,
            "confirmation": verify_applied(repo, commit, parent, marker, dec)}


def verify_applied(repo, commit, parent, marker, decision):
    row = repo.commit(commit)
    require([x["sha"] for x in row["parents"]] == [parent] and row["message"].splitlines()[-1:] == [marker],
            "committed parent or inbox marker differs")
    blob, raw = repo.file(commit, CONTROL)
    require(blob == decision["new_blob"] and raw == decision["content"].encode(), "committed content differs")
    head = repo.head(OPS)
    require(repo.reachable(commit, head), "applied commit is absent from operations branch history")
    current_blob, current = repo.file(head, CONTROL)
    now_record = json.loads(current)["tasks"].get(KEY)
    return {"commit": commit, "parent": parent, "new_blob": blob, "observed_head": head,
            "observed_blob": current_blob, "observed_task": now_record}


def completion(row, status):
    decision = row["planner_decision"]
    expected = json.loads(decision["content"])["tasks"][KEY]
    if row["confirmation"]["observed_task"] != expected:
        return "applied_but_superseded"
    return status


def handle(repo, req_sha, r, receipt, now=utc, attempt_no=1):
    plan = planner(repo, receipt)
    event = repo.commit(req_sha)
    created = dt.datetime.fromisoformat(event["committer"]["date"].replace("Z", "+00:00"))
    marker = "W19-Inbox-Commit: " + oid(req_sha)
    since = created - dt.timedelta(minutes=3)
    if "checkpoint" in r:
        receipt["checkpoint_verification"] = check_checkpoint(repo, r["checkpoint"])
    for attempt in range(MAX_ATTEMPTS):
        t = now()
        require(r["op"] == "diagnostic" or -dt.timedelta(minutes=2) <= t-created <= MAX_AGE,
                "stale inbox request timestamp")
        require(repo.head(INBOX) == req_sha, "inbox request superseded")
        ops, legacy = repo.head(OPS), repo.head(LEGACY)
        ob, raw = repo.file(ops, CONTROL)
        lb, old = repo.file(legacy, OLD_CONTROL)
        row = {"attempt": attempt+1, "operations_head": ops, "operations_blob": ob,
               "legacy_head": legacy, "legacy_blob": lb, "observed_at": timestamp(t)}
        receipt["attempts"].append(row)
        if r["op"] != "diagnostic":
            prior = repo.prior(ops, marker, since)
            if prior:
                history = confirm_history(repo, prior, marker, r, plan)
                row["replayed_decision"] = history
                status = completion(history, "already_applied")
                if status == "already_applied" and r["op"] in ("claim", "heartbeat"):
                    # Historical success is insufficient to confer current ownership.
                    probe = {"op": "claim", "run_id": r["run_id"], "track": "lefttosolve",
                             "task": TASK, "now": timestamp(t)}
                    current = plan(raw, probe, ops, ob, legacy_raw=old, legacy_head=legacy, legacy_blob=lb)
                    row["current_ownership_action"] = probe
                    row["current_ownership_decision"] = current
                    if current["status"] != "owned" or current["generation"] != history["planner_decision"]["generation"]:
                        status = "applied_but_no_current_ownership"
                if repo.head(OPS) != ops or repo.head(LEGACY) != legacy:
                    row["outcome"] = "snapshot_changed_during_reconciliation"
                    continue
                return status
            require(attempt_no == 1, "a rerun cannot initiate a new write")
        action = dict(r, op="claim" if r["op"] == "diagnostic" else r["op"], track="lefttosolve",
                      task=TASK, now=timestamp(t))
        row["action"] = action
        try:
            dec = plan(raw, action, ops, ob, legacy_raw=old, legacy_head=legacy, legacy_blob=lb)
        except ValueError as e:
            # These are messages from the hash-pinned unmodified planner.
            row["planner_exception"] = {"type": "ValueError", "message": str(e)}
            return "planner_refused"
        row["planner_decision"] = dec
        require(dec["expected_head"] == ops and dec["expected_blob"] == ob and dec["legacy_head"] == legacy,
                "planner returned different immutable snapshots")
        if r["op"] == "diagnostic":
            return "diagnostic"
        require(repo.head(INBOX) == req_sha, "inbox request superseded")
        if repo.head(OPS) != ops or repo.head(LEGACY) != legacy:
            row["outcome"] = "snapshot_changed_before_write"
            continue
        if not dec["changed"]:
            return "already_owned" if dec["status"] == "owned" else "planner_declined"
        content = checked_delta(raw, dec, action)
        try:
            commit = repo.append(ops, content, r["op"], message_for(legacy, action["now"], marker))
        except TransportError as e:
            row["mutation_error"] = str(e)
            remote = repo.head(OPS)
            commit = repo.prior(remote, marker, since)
            if commit:
                row["replayed_decision"] = confirm_history(repo, commit, marker, r, plan)
                row["legacy_head_after_write"] = repo.head(LEGACY)
                if row["legacy_head_after_write"] != row["replayed_decision"]["legacy_head"]:
                    return "applied_legacy_moved"
                return completion(row["replayed_decision"], "applied_reconciled")
            if remote != ops:
                require(repo.reachable(ops, remote), "operations history was rewritten")
                row["outcome"] = "concurrent_commit_replan"
                continue
            raise Refusal("write unconfirmed; reconcile the request before sending another") from None
        row["confirmation"] = verify_applied(repo, commit, ops, marker, dec)
        row["legacy_head_after_write"] = repo.head(LEGACY)
        if row["legacy_head_after_write"] != legacy:
            # The published protocol protects operations by CAS and rechecks legacy.
            # Surface any independent legacy move after CAS rather than silently issuing another mutation.
            return "applied_legacy_moved"
        return completion(row, "applied")
    raise Refusal("concurrent changes exhausted bounded replans")


def main():
    receipt = {"repository": REPOSITORY, "task": KEY, "attempts": []}
    folder = Path(os.environ["RUNNER_TEMP"]) / "w19-relay"
    folder.mkdir(mode=0o700, exist_ok=True)
    token = os.environ.get("GITHUB_TOKEN", "")
    rc = 1
    try:
        require(sys.argv[1:] in (["inspect"], ["apply"]), "unsupported invocation")
        require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and
                os.environ.get("GITHUB_REF") == "refs/heads/" + INBOX and
                os.environ.get("GITHUB_EVENT_NAME") == "push", "invalid Actions invocation")
        event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
        sha = oid(os.environ["GITHUB_SHA"])
        require(event["after"] == sha and event["ref"] == "refs/heads/" + INBOX and
                not event["deleted"] and not event["forced"], "invalid or forced inbox push")
        repo = GitHub(token)
        rb, raw = repo.file(sha, REQUEST, 2048)
        r = request(raw)
        receipt.update(inbox_commit=sha, request_blob=rb, request=r)
        if r["op"] != "diagnostic":
            require(not event["created"] and [p["sha"] for p in repo.commit(sha)["parents"]] == [oid(event["before"])],
                    "mutations require one new non-merge inbox commit")
            files = repo.rest("/commits/" + sha + "?per_page=2")
            changed = files.get("files", [])
            require(len(changed) == 1 and changed[0]["filename"] == REQUEST and
                    changed[0]["status"] in ("added", "modified"), "mutation push must change only request.json")
        if sys.argv[1] == "inspect" and r["op"] != "diagnostic":
            with open(os.environ["GITHUB_OUTPUT"], "a", encoding="ascii") as stream:
                stream.write("mutate=true\n")
            status = "validated"
        else:
            require(sys.argv[1] == "inspect" or r["op"] != "diagnostic", "diagnostic must run read-only")
            status = handle(repo, sha, r, receipt, attempt_no=int(os.environ["GITHUB_RUN_ATTEMPT"]))
        receipt["outcome"] = status
        rc = int(status not in ("validated","diagnostic","applied","already_owned","already_applied","applied_reconciled"))
    except Refusal as e:
        receipt.update(outcome="refused", error=str(e))
    except (KeyError, TypeError, ValueError, OSError, RecursionError):
        receipt.update(outcome="failed", error="unexpected data or runner failure")
    payload = json.dumps(receipt, ensure_ascii=False, indent=2).encode("utf-8")
    if token and token.encode() in payload:
        payload = b'{"outcome":"failed","error":"credential in prospective artifact"}'
        rc = 1
    (folder / "receipt.json").write_bytes(payload + b"\n")
    print("w19 lease relay:", receipt["outcome"])
    return rc


if __name__ == "__main__":
    sys.exit(main())
