#!/usr/bin/env python3
"""Focused source-level ownership refusal checks; never creates proof evidence."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import types


def binding(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def load(path):
    raw = path.read_bytes()
    module = types.ModuleType("reviewed_outer")
    module.__file__ = str(path)
    exec(compile(raw, str(path), "exec"), module.__dict__)
    return module, raw


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--reader", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if args.output.exists():
        raise FileExistsError("Review outputs are immutable")
    outer, source = load(args.reader)
    root = Path(__file__).resolve().parents[1]
    repo = root.parent / "e128-coordination-026b"
    git_env = dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_OPTIONAL_LOCKS="0", GIT_TERMINAL_PROMPT="0")
    git_receipts = []
    def git(path):
        argv = ["git", "-C", str(repo), "show", outer.CLAIM + ":" + path]
        p = subprocess.run(argv, env=git_env, capture_output=True, timeout=20)
        git_receipts.append({"argv": argv, "exit_code": p.returncode,
                             "stdout": binding(p.stdout), "stderr": binding(p.stderr)})
        if p.returncode != 0 or p.stderr:
            raise ValueError("Read-only cached Git input failed: " + repr(p.stderr))
        return p.stdout
    claim_raw = git(outer.PREFIX + "/claim.json")
    original = git("SWARM_STATE.md").decode()
    # This independently locates the one genuine original canonical claim line.
    matches = [(n, line) for n, line in enumerate(original.splitlines(), 1)
               if line.startswith("CLAIMED(" + outer.SESSION + ", ")
               and (": " + outer.SCOPE + " ") in line]
    if not matches:
        matches = [(n, line) for n, line in enumerate(original.splitlines(), 1)
                   if line.startswith("CLAIMED(" + outer.SESSION + ", ") and outer.SCOPE in line]
    if len(matches) != 1:
        raise ValueError("Expected one actual original claim line")
    number, text = matches[0]

    def check_ledger(ledger, record=None):
        # Mutation fixtures intentionally retain the old reported claim line.
        # A genuine independent recomputation must refuse later release/takeover.
        latest = record or {"line_number": number, "text": text,
                            "status": "CLAIMED", "owner": outer.SESSION}
        files = {}
        raw = ledger.encode()
        for phase, timestamp in [("start", "2026-12-14T12:30:00Z"), ("finish", "2026-12-14T12:31:00Z")]:
            prefix = "ownership/" + phase + "/"
            value = {"schema_version": 1, "phase": phase, "repository": outer.REPOSITORY,
                     "branch": outer.BRANCH, "expected_claim_commit": outer.CLAIM,
                     "session_id": outer.SESSION, "scope": outer.SCOPE, "active": True,
                     "observed_head": outer.CLAIM, "observed_at_utc": timestamp,
                     "claim": {"path": outer.PREFIX + "/claim.json", **binding(claim_raw)},
                     "ledger": {"path": "SWARM_STATE.md", **binding(raw)},
                     "latest_explicit_scope_record": latest}
            files[prefix + "claim.json"] = claim_raw
            files[prefix + "ledger.md"] = raw
            files[prefix + "record.json"] = json.dumps(value).encode()
        reviewed = {"ownership_claim": {"path": outer.PREFIX + "/claim.json", **binding(claim_raw)}}
        outer.ownership(files, reviewed, types.SimpleNamespace(), outer.Audit())

    cases = []
    def case(label, suffix, reject):
        error = None
        try:
            check_ledger(original + ("\n" + suffix + "\n" if suffix else ""))
        except Exception as exc:
            error = {"type": type(exc).__name__, "message": str(exc)}
        cases.append({"case": label, "expected_refusal": reject, "refused": error is not None,
                      "passed": (error is not None) == reject, "error": error,
                      "suffix": suffix})
    case("actual immutable complete ledger and historical TRANSFERRED prose", "", False)
    case("later canonical OPEN", "OPEN: " + outer.SCOPE, True)
    case("later canonical foreign claim", "CLAIMED(sess-20261214-9999-ffff, 2026-12-14T12:32:00Z): " + outer.SCOPE, True)
    case("later task-first transfer", outer.SCOPE + ": TRANSFERRED(sess-20261214-9999-ffff)", True)
    case("later table release", "| " + outer.SCOPE + " | PROVED_RELEASED(" + outer.SESSION + ") | retained evidence |", True)
    case("later Markdown bullet OPEN", "- OPEN: `" + outer.SCOPE + "`", True)
    case("later scope suffix is unrelated", "OPEN: " + outer.SCOPE + "_other", False)
    case("incidental prose does not release", "Root remains OPEN; " + outer.SCOPE + " receipt work continues.", False)
    case("another primary scope mentioning ours is unrelated", "OPEN: other_scope; notes refer to " + outer.SCOPE, False)
    result = {"schema_version": 1, "scope": "source-level ownership parser only; no native or receipt acceptance",
              "reader": binding(source), "original_claim": binding(claim_raw),
              "original_ledger": binding(original.encode()), "git_receipts": git_receipts,
              "cases": cases, "checks": len(cases), "passed": sum(c["passed"] for c in cases),
              "complete": all(c["passed"] for c in cases), "new_lean_or_kernel_execution": False,
              "archive_execution": False, "remote_mutation": False}
    with args.output.open("x") as stream:
        json.dump(result, stream, indent=2, sort_keys=True)
        stream.write("\n")
    print(json.dumps({"checks": len(cases), "passed": result["passed"], "complete": result["complete"],
                      "report": binding(args.output.read_bytes())}, sort_keys=True))
    return 0 if result["complete"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
