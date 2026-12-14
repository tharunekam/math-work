#!/usr/bin/env python3
"""Read-only current-main identity rebind; does not run Lean or fetch file bodies."""
import datetime
import hashlib
import json
from pathlib import Path
import subprocess
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parent / "upstream-current"
REQUEST_SHA = "40070ba8a43e8ffaa244ee7b7e649a3c633b02536c6feb2e216b9b45d7df769e"
REPOSITORY = "lefttosolve2/open-math-agents"
SESSION = "sess-20261214-0607-026b"
OWNERSHIP = "13800effa4fd61e7ca54f9dfb2ac8ad5e3b7311e"
EXPECTED_TOOLS = "56c04ca50ec38467fe6009ec6e9a04e1d56a90ae"
checks = []
commands = []


def sha(b):
    return hashlib.sha256(b).hexdigest()


def blob(b):
    return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()


def check(ok, label, actual=None):
    checks.append({"check": label, "ok": bool(ok), "actual": actual})
    if not ok:
        raise ValueError(label)


def git(*args):
    argv = ["git", "-C", str(REPO), *args]
    i = len(commands)
    before = datetime.datetime.now(datetime.timezone.utc).isoformat()
    t = time.monotonic()
    p = subprocess.run(argv, capture_output=True, timeout=120)
    prefix = f"current-{i:02d}"
    (HERE / (prefix + ".stdout")).write_bytes(p.stdout)
    (HERE / (prefix + ".stderr")).write_bytes(p.stderr)
    commands.append({"argv": argv, "started_utc": before,
        "elapsed_seconds": time.monotonic() - t, "exit_code": p.returncode,
        "stdout_path": prefix + ".stdout", "stdout_bytes": len(p.stdout),
        "stdout_sha256": sha(p.stdout), "stderr_path": prefix + ".stderr",
        "stderr_bytes": len(p.stderr), "stderr_sha256": sha(p.stderr)})
    check(p.returncode == 0, "native Git command exits zero", argv)
    return p.stdout


def tree(raw):
    result = {}
    for record in raw.split(b"\0"):
        if not record:
            continue
        meta, name = record.split(b"\t", 1)
        mode, kind, oid = meta.decode().split()
        path = name.decode()
        check(path not in result, "tree path is unique", path)
        result[path] = {"mode": mode, "type": kind, "git_blob": oid}
    return result


def main():
    output = HERE / "current-canonical-rebind.json"
    if output.exists():
        raise FileExistsError("Refusing to overwrite prior observation")
    report = {"schema": "e107-root-r2-current-canonical-rebind-v1",
        "session_id": SESSION, "ownership_commit": OWNERSHIP,
        "scope": "e107_root_r2_publication_026b", "complete": False,
        "current_file_bodies_materialized": False,
        "current_file_sha256_independently_recomputed": False,
        "source_candidate_bytes_independently_recomputed": False,
        "hosted_clean_fork_replay_required": True,
        "upstream_or_fork_mutated": False, "lean_executed": False}
    try:
        raw = (HERE / "accepted-request.json").read_bytes()
        check(sha(raw) == REQUEST_SHA, "accepted official request byte binding")
        req = json.loads(raw)
        trusted = req["upstream"]["trusted_files"]
        canonical = req["canonical"]
        rows = trusted + canonical
        paths = [x["path"] for x in rows]
        check(len(trusted) == 103 and len(canonical) == 6 and len(set(paths)) == 109,
              "exact original input inventory", [len(trusted), len(canonical)])
        check((HERE / "required-paths.txt").read_bytes() == ("\n".join(paths) + "\n").encode(),
              "minimal replay path list is exact")
        origin = git("remote", "get-url", "origin").decode().strip()
        check(origin == "https://github.com/" + REPOSITORY + ".git",
              "isolated native Git remote is exact public upstream")
        head = git("rev-parse", "HEAD").decode().strip()
        tracking = git("rev-parse", "refs/remotes/origin/main").decode().strip()
        check(head == tracking and len(head) == 40, "HEAD is fetched main", head)
        commit = git("cat-file", "commit", head)
        current_tools = git("rev-parse", head + ":tools").decode().strip()
        check(current_tools == req["upstream"]["tools_tree"] == EXPECTED_TOOLS,
              "entire tools tree unchanged", current_tools)
        entries = tree(git("ls-tree", "-r", "-z", head, "--", *paths))
        check(set(entries) == set(paths), "all and only109 requested current file tree entries")
        bound = []
        for row in rows:
            actual = entries[row["path"]]
            check(actual["type"] == "blob" and actual["git_blob"] == row["git_blob"],
                  "current Git blob equals authenticated original", row["path"])
            if row["path"].startswith(("data/", "reductions/")):
                check(actual["mode"] == "100644", "canonical/data file has ordinary file mode", row["path"])
            bound.append({**row, "current_mode": actual["mode"],
                "source_commit": head,
                "evidence": "exact Git blob identity; original bytes and SHA256 bound by authenticated accepted stock artifact"})
        tools_entries = tree(git("ls-tree", "-r", "-z", head, "--", "tools"))
        check(set(tools_entries) == {p for p in paths if p.startswith("tools/")},
              "complete tools tree has exactly original98 files", len(tools_entries))
        target = req["candidate"]["path"]
        absent = git("ls-tree", "-z", head, "--", target)
        check(absent == b"", "exact candidate target absent from current main", target)
        direct = canonical[-1]
        check(direct["module"] == req["candidate"]["imports"][0],
              "canonical direct prerequisite matches literal original import")
        check(entries[direct["path"]]["git_blob"] == direct["git_blob"],
              "canonical direct prerequisite present at exact blob", direct["path"])
        candidate = (HERE.parent / "official-stock-review/candidate-Root.lean").read_bytes()
        check(len(candidate) == req["candidate"]["bytes"] <= 524288,
              "unchanged candidate respects source size limit", len(candidate))
        check(sha(candidate) == req["candidate"]["sha256"] and blob(candidate) == req["candidate"]["git_blob"],
              "unchanged candidate full byte and Git object binding")
        remote = git("ls-remote", "origin", "refs/heads/main").decode().splitlines()
        check(remote == [head + "\trefs/heads/main"], "fetched base still advertised main at final check", remote)
        report.update({"complete": True, "status": "CURRENT_CANONICAL_IDENTITIES_MATCH_ACCEPTED_INPUTS",
            "observed_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "repository": REPOSITORY, "current_main": head, "current_tools_tree": current_tools,
            "current_commit_payload_sha256": sha(commit),
            "accepted_stock_head": "082fe10af625af3cfbeae20f64412eaffa941213",
            "accepted_stock_run": 49251552545,
            "accepted_request_sha256": REQUEST_SHA,
            "accepted_upstream_base": req["upstream"]["commit"],
            "all109_git_blob_identities_equal": True, "all109_original_sha256_bindings_retained": True,
            "trusted_files": bound[:103], "canonical": bound[103:],
            "candidate": req["candidate"], "target_absent": True,
            "direct_prerequisite": direct, "direct_prerequisite_present": True,
            "source_candidate_bytes_independently_recomputed": True,
            "file_body_limit": "This current-base observation verifies native Git tree/object identities only. The prior complete stock artifact authenticated the corresponding original file bytes/SHA256. Fresh hosted fork replay must rehash all current file bodies before invoking the unchanged official checker.",
            "required_paths": {"path": "required-paths.txt", "count": 109,
                "sha256": sha((HERE / "required-paths.txt").read_bytes())}})
    except Exception as exc:
        report["error"] = type(exc).__name__ + ": " + str(exc)
    report["checks"] = checks
    report["commands"] = commands
    report["check_count"] = len(checks)
    report["failed_checks"] = sum(not x["ok"] for x in checks)
    output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"complete": report["complete"], "status": report.get("status"),
        "current_main": report.get("current_main"), "checks": len(checks),
        "error": report.get("error"), "report_sha256": sha(output.read_bytes())}))
    return 0 if report["complete"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
