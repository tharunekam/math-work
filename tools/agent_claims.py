"""Plan guarded ownership and delivery updates for exact research tasks."""

import argparse
import datetime as dt
import hashlib
import json
from pathlib import Path
import re


TRACKS = {"lefttosolve", "justin-sun", "cleanup"}
SLUG = re.compile(r"[a-z0-9]+(?:[.-][a-z0-9]+)*")
CATALOG_ID = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]*")
GIT_SHA = re.compile(r"[0-9a-f]{40}")
PROOF_SHA = re.compile(r"[0-9a-f]{64}")
OMA_RECEIPT = re.compile(
    r"https://(?:lefttosolve\.com/api/submissions/[0-9a-f]{24}"
    r"|github\.com/lefttosolve2/open-math-agents/pull/[1-9][0-9]*)")
LEASE = dt.timedelta(minutes=90)
ACTIONABLE = {"work", "ready"}


def git_blob(raw):
    return hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()


def read_snapshot(raw, head, blob):
    if raw is None or not isinstance(head, str) or not GIT_SHA.fullmatch(head) or blob != git_blob(raw):
        raise ValueError("the registry snapshot does not match its Git object IDs")
    return json.loads(raw)


def utc(timestamp):
    value = dt.datetime.fromisoformat(timestamp)
    if value.tzinfo is None:
        raise ValueError("the time must include a time zone")
    return value.astimezone(dt.UTC)


def timestamp(value):
    return value.isoformat().replace("+00:00", "Z")


def identifier(value, pattern, field):
    if not isinstance(value, str) or not 0 < len(value) <= 180 or not pattern.fullmatch(value):
        raise ValueError(f"invalid {field}")
    return value


def checkpoint_ref(value):
    if not isinstance(value, dict) or set(value) != {"commit", "path"}:
        raise ValueError("a checkpoint requires a commit SHA and a repository path")
    identifier(value["commit"], GIT_SHA, "checkpoint commit")
    path = value["path"]
    if not isinstance(path, str) or "\\" in path or "\x00" in path:
        raise ValueError("invalid checkpoint path")
    if any(part in {"", ".", ".."} for part in path.split("/")):
        raise ValueError("invalid checkpoint path")
    return value


def live(expiry, now):
    return expiry is not None and utc(expiry) > now


def legacy_status(legacy, target, now):
    entry = legacy.get(target) or {}
    lease = entry.get("lease") or {}
    intent = entry.get("publish_intent") or {}
    if live(lease.get("expires_at"), now) or intent.get("state") == "authorized":
        return "legacy_owned"
    stage = (entry.get("record") or {}).get("stage")
    if stage == "accepted":
        return "legacy_accepted"
    return None


def older_work(state, track, legacy, now):
    pending = []
    prefix = track + ":"
    for key, entry in state["tasks"].items():
        if not key.startswith(prefix) or entry["phase"] not in ACTIONABLE:
            continue
        status = legacy_status(legacy, key.removeprefix(prefix), now)
        if status == "legacy_accepted":
            continue
        pending.append({"task": key, "phase": entry["phase"], "checkpoint": entry.get("checkpoint"),
                        "owned": status == "legacy_owned" or live(entry["expires_at"], now),
                        "opened_at": entry["opened_at"]})
    return sorted(pending, key=lambda row: (row["phase"] != "ready", row["owned"], row["opened_at"], row["task"]))


def plan(raw, action, head, blob, *, legacy_raw=None, legacy_head=None, legacy_blob=None):
    state = read_snapshot(raw, head, blob)
    if (state["schema_version"] != 1 or type(state["revision"]) is not int
            or not isinstance(state["tasks"], dict)):
        raise ValueError("unsupported agent operations registry")
    track = action["track"]
    if track not in TRACKS:
        raise ValueError("unknown track")
    run_id = identifier(action["run_id"], SLUG, "run ID")
    now = utc(action["now"])
    operation = action["op"]
    result = {"expected_head": head, "expected_blob": blob, "revision": state["revision"],
              "changed": False}
    legacy = {}
    if track == "lefttosolve":
        legacy = read_snapshot(legacy_raw, legacy_head, legacy_blob)["targets"]
        result["legacy_head"] = legacy_head
    if operation == "claim_next":
        pending = older_work(state, track, legacy, now)
        available = next((row for row in pending if not row["owned"]), None)
        if available is None:
            return {**result, "status": "support_active" if pending else "queue_clear",
                    "earlier_tasks": pending}
        target = available["task"].removeprefix(track + ":")
        operation = "claim"
    else:
        target = action["task"]
    target = identifier(target, CATALOG_ID if track == "lefttosolve" else SLUG, "task")
    key = f"{track}:{target}"
    result["task"] = key
    record = state["tasks"].get(key)
    if track == "lefttosolve":
        status = legacy_status(legacy, target, now)
        reconciling_submission = (
            record is not None and record["phase"] == "submitted"
            and record.get("proof_sha256")
            and operation in {"claim", "complete", "release"}
        )
        if status and (status != "legacy_accepted" or not reconciling_submission):
            return {**result, "status": status}

    if not record:
        if operation != "claim":
            raise ValueError("claim the task before recording progress")
        pending = older_work(state, track, legacy, now) if track != "cleanup" else []
        if pending:
            return {**result, "status": "finish_existing_work", "earlier_tasks": pending}
        record = {"generation": 0, "run_id": None, "expires_at": None, "phase": "work",
                  "checkpoint": None, "opened_at": timestamp(now)}

    active = live(record["expires_at"], now)
    owner = active and record["run_id"] == run_id
    result.update(generation=record["generation"], phase=record["phase"],
                  checkpoint=record["checkpoint"], run_id=record["run_id"], expires_at=record["expires_at"])
    if operation == "claim":
        if record["phase"] == "complete":
            return {**result, "status": "completed"}
        if active:
            return {**result, "status": "owned" if owner else "busy"}
        if any(other["run_id"] == run_id and live(other["expires_at"], now)
               for other in state["tasks"].values()):
            return {**result, "status": "finish_your_current_task"}
        if record["phase"] == "blocked":
            if not action.get("reason", "").strip():
                return {**result, "status": "blocked", "reason": record["reason"]}
            record["phase"] = "work"
            record["reason"] = action["reason"]
        record["generation"] += 1
        record["run_id"] = run_id
    else:
        generation = action.get("generation")
        if not owner or type(generation) is not int or generation != record["generation"]:
            raise ValueError("the run does not hold this task at the supplied generation")
        record_progress(record, action, track)

    record["expires_at"] = timestamp(now + LEASE) if operation in {"claim", "heartbeat", "rework"} else None
    state["tasks"][key] = record
    state["revision"] += 1
    content = json.dumps(state, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    result.update(changed=True, status=operation, revision=state["revision"], run_id=run_id,
                  generation=record["generation"], phase=record["phase"], checkpoint=record["checkpoint"],
                  expires_at=record["expires_at"], new_blob=git_blob(content.encode()), content=content)
    return result


def record_progress(record, action, track):
    operation = action["op"]
    if "checkpoint" in action:
        record["checkpoint"] = checkpoint_ref(action["checkpoint"])
    if operation in {"heartbeat", "release"}:
        return
    if record["checkpoint"] is None:
        raise ValueError("record an immutable checkpoint with the outcome")
    if operation in {"block", "rework"}:
        reason = action.get("reason", "").strip()
        if not reason:
            raise ValueError("record the blocker or the reason for rework")
        record.update(phase="blocked" if operation == "block" else "work", reason=reason)
        return
    if operation == "ready":
        if record["phase"] not in ACTIONABLE:
            raise ValueError("reconcile the current delivery before replacing a ready result")
        if track == "lefttosolve":
            record["proof_sha256"] = identifier(action["proof_sha256"], PROOF_SHA, "proof digest")
        record["phase"] = "ready"
        return

    url = action.get("url", "")
    if not isinstance(url, str) or not re.fullmatch(r"https://[^\s]+", url):
        raise ValueError("record the observed delivery URL")
    if operation == "submit":
        if record["phase"] not in {"ready", "submitted"}:
            raise ValueError("verify the result before recording its submission")
        if track == "lefttosolve" and not OMA_RECEIPT.fullmatch(url):
            raise ValueError("record a Left to Solve receipt or an official upstream PR")
        if record.get("submission", url) != url:
            raise ValueError("continue tracking the existing submission")
        record.update(phase="submitted", submission=url)
    elif operation == "complete":
        if track != "cleanup" and record["phase"] != "submitted":
            raise ValueError("record the verified submission before crediting acceptance")
        if track == "lefttosolve":
            merge = identifier(action["merge_commit"], GIT_SHA, "upstream merge commit")
            digest = identifier(action["proof_sha256"], PROOF_SHA, "merged proof digest")
            if digest != record.get("proof_sha256", digest):
                raise ValueError("the merged proof does not match the verified source")
            expected_url = f"https://github.com/lefttosolve2/open-math-agents/commit/{merge}"
            if url != expected_url:
                raise ValueError("record the exact canonical merge URL")
            record.update(merge_commit=merge, proof_sha256=digest)
        record.update(phase="complete", destination=url)
    else:
        raise ValueError("unknown agent operations action")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--state", type=Path, required=True)
    parser.add_argument("--action", type=Path, required=True)
    parser.add_argument("--head", required=True, help="immutable agent-operations branch head")
    parser.add_argument("--blob", required=True, help="registry blob SHA at that head")
    parser.add_argument("--legacy-state", type=Path, help="Left to Solve control during active handoffs")
    parser.add_argument("--legacy-head")
    parser.add_argument("--legacy-blob")
    args = parser.parse_args()
    try:
        legacy = args.legacy_state.read_bytes() if args.legacy_state else None
        proposal = plan(args.state.read_bytes(), json.loads(args.action.read_bytes()), args.head, args.blob,
                        legacy_raw=legacy, legacy_head=args.legacy_head, legacy_blob=args.legacy_blob)
    except (OSError, ValueError, KeyError, TypeError) as error:
        parser.exit(1, f"{error}\n")
    print(json.dumps(proposal, indent=2))


if __name__ == "__main__":
    main()
