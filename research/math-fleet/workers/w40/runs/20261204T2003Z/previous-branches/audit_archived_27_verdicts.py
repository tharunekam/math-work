"""Read and bind the archived verdicts of 27 already submitted upstream Lean proofs."""
import base64
import concurrent.futures
import datetime
import gzip
import hashlib
import io
import json
import os
import pathlib
import re
import subprocess
import time
import zipfile

UPSTREAM = "lefttosolve2/open-math-agents"
FORK = "tharunekam/open-math-agents"

def utc():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()

def sha(data):
    return hashlib.sha256(data).hexdigest()

def get(route):
    for attempt in range(3):
        proc = subprocess.run(["gh", "api", route], capture_output=True, timeout=45)
        if proc.returncode == 0:
            return proc.stdout
        # Only expose the HTTP status, never any authorization header or redirect.
        code = re.search(rb"HTTP (\d{3})", proc.stderr)
        status = code.group(1).decode() if code else "unknown"
        if status not in ("500", "502", "503", "504") or attempt == 2:
            raise RuntimeError("GitHub REST HTTP " + status)
        time.sleep(attempt + 1)

def api(repo, path):
    return json.loads(get("repos/" + repo + "/" + path))

def source_blob(repo, blob):
    reply = api(repo, "git/blobs/" + blob)
    raw = base64.b64decode(reply["content"])
    actual = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    assert actual == blob == reply["sha"], "Git blob identity mismatch"
    return {"bytes": len(raw), "sha256": sha(raw), "git_blob": actual}

def audit(seed):
    number, head, path = seed["number"], seed["head"], seed["file"]
    art = seed["artifact"]
    row = {"pr": number, "head": head, "path": path, "source_git_blob": seed["source_git_blob"],
           "official_job": seed["official_job"], "artifact_id": art["id"],
           "expected_zip_digest": art["digest"], "log_verdict": seed["verdict"], "gaps": []}
    try:
        pr = api(UPSTREAM, "pulls/" + str(number))
        row["live_pr"] = {"state": pr["state"], "merged": pr["merged"], "head": pr["head"]["sha"],
                          "repository": pr["head"]["repo"]["full_name"], "mergeable": pr["mergeable"],
                          "mergeable_state": pr["mergeable_state"], "base": pr["base"]["ref"]}
        assert pr["head"]["sha"] == head and pr["head"]["repo"]["full_name"] == FORK, "current head differs"
    except Exception as err:
        row["gaps"].append("current head: " + str(err))
    try:
        row["source"] = source_blob(FORK, seed["source_git_blob"])
    except Exception as err:
        row["gaps"].append("fetch source by git blob: " + str(err))
    try:
        run = api(UPSTREAM, "actions/runs/" + str(seed["run"]))
        row["checker"] = {k: run.get(k) for k in ["id", "path", "event", "head_sha", "status", "conclusion", "run_attempt", "workflow_id"]}
        assert run["head_sha"] == head and run["id"] == seed["run"] and run["conclusion"] == "success", "run identity mismatch"
    except Exception as err:
        row["gaps"].append("checker run: " + str(err))
    try:
        archive = get("repos/" + UPSTREAM + "/actions/artifacts/" + str(art["id"]) + "/zip")
        assert len(archive) == art["size_in_bytes"] and "sha256:" + sha(archive) == art["digest"], "archive digest or size mismatch"
        with zipfile.ZipFile(io.BytesIO(archive)) as zf:
            row["archive_members"] = [{"name": f.filename, "bytes": f.file_size, "sha256": sha(zf.read(f))} for f in zf.infolist()]
            assert zf.namelist().count("verdict.json") == 1, "missing or ambiguous verdict.json"
            row["archived_pr_number"] = int(zf.read("pr.txt").decode("ascii").strip())
            assert row["archived_pr_number"] == number, "archived PR number mismatch"
            member = zf.read("verdict.json")
        verdict = json.loads(member)
        row.update({"archive_zip_base64": base64.b64encode(archive).decode(), "archive_bytes": len(archive),
                    "verdict_member_sha256": sha(member), "verdict_member_bytes": len(member),
                    "verdict_json": verdict})
        assert verdict["file"] == path and verdict["verdict"] == seed["verdict"], "member does not match log's file and verdict"
        assert verdict["ok"] is True and verdict["theorem"] and verdict["target"], "member missing accepted theorem or target"
        row["archive_verdict_verified"] = True
    except Exception as err:
        row["gaps"].append("verdict archive: " + str(err))
    return row

def main():
    src = pathlib.Path(os.environ["AUDIT_INPUT"]).read_bytes()
    source = json.loads(src)
    start = utc()
    main_ref = api(UPSTREAM, "commits/main")
    root = api(UPSTREAM, "git/trees/" + main_ref["commit"]["tree"]["sha"])
    assert not root["truncated"]
    proof_tree_sha = next(item["sha"] for item in root["tree"] if item["path"] == "proofs")
    proof_tree = api(UPSTREAM, "git/trees/" + proof_tree_sha)
    assert not proof_tree["truncated"]
    canonical = {"proofs/" + item["path"]: item["sha"] for item in proof_tree["tree"]}
    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        rows = list(pool.map(audit, source["records"]))
    for row in rows:
        row["canonical_blob_at_path"] = canonical.get(row["path"])
    record = {"upstream": UPSTREAM, "started": start, "completed": utc(), "input_sha256": sha(src),
              "canonical_main": main_ref["sha"], "proofs_tree": proof_tree_sha,
              "audit_run": os.environ["GITHUB_RUN_ID"], "audit_head": os.environ["GITHUB_SHA"], "records": rows}
    raw = (json.dumps(record, ensure_ascii=True, sort_keys=True, indent=2) + "\n").encode()
    pathlib.Path("archived-27-verdicts.json").write_bytes(raw)
    data = base64.b64encode(gzip.compress(raw, mtime=0)).decode()
    print("W40_VERDICT_SHA " + sha(raw))
    print("W40_VERDICT_RESULT", len(rows), sum(bool(r.get("archive_verdict_verified")) for r in rows))
    for bad in rows:
        if bad["gaps"]:
            print("W40_VERDICT_GAP", bad["pr"], bad["gaps"])
    for i in range(0, len(data), 6000):
        print("W40_VERDICT_CHUNK", i // 6000, data[i:i+6000])

if __name__ == "__main__":
    main()
