#!/usr/bin/env python3
"""Authenticate existing H3 evidence only. Does not install or execute Lean."""
import base64, gzip, hashlib, io, json, os, re, subprocess, sys, tarfile, time
from pathlib import Path
import urllib.error, urllib.parse, urllib.request, zipfile
SESSION = "sess-20261214-0558-9464"
REPO = "tharunekam/math-work"
REPO_ID, RUN, ATTEMPT = 1481102258, 48910875871, 1
HARNESS = "8bb9f8242ea40b4aad37bc471d86e4b1268202b0"
SOURCE = "61fa3e91347285df3e135ed9ecc204f34b9a0f56"
PACK = Path("historical/verification/erdos1052/session-f2f3/h3-grid/resource-batch")
OUT = Path("result")
API = "https://api.github.com/repos/" + REPO
PINS = Path(__file__).with_name("pins.json")
TOKEN = os.environ.get("GH_TOKEN", "")

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def save(name, value):
    path = OUT / name
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = json.dumps(value, indent=2, sort_keys=True).encode() + b"\n"
    path.write_bytes(raw)
    return raw

def git(root, *args):
    return subprocess.check_output(["git", "-C", root, *args], text=True).strip()

def api_request(path):
    return urllib.request.Request(API + path, headers={
        "Accept": "application/vnd.github+json", "Authorization": "Bearer " + TOKEN,
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "math-work-h3-evidence-9464"})

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def get_json(path, output):
    with urllib.request.build_opener(NoRedirect).open(api_request(path), timeout=60) as r:
        require(r.status == 200, "GitHub API GET failed")
        raw = r.read()
    (OUT / output).parent.mkdir(parents=True, exist_ok=True)
    (OUT / output).write_bytes(raw)
    return json.loads(raw)

def download(a, dest):
    try:
        urllib.request.build_opener(NoRedirect).open(api_request("/actions/artifacts/" + str(a["id"]) + "/zip"), timeout=60)
        raise RuntimeError("artifact endpoint did not return its documented redirect")
    except urllib.error.HTTPError as e:
        require(e.code in (301, 302, 303, 307, 308), "artifact API did not redirect")
        location = e.headers.get("Location", "")
    u = urllib.parse.urlsplit(location)
    require(u.scheme == "https" and u.hostname and not u.username and not u.password, "invalid artifact redirect")
    # Never forward the GitHub credential to signed artifact storage.
    with urllib.request.urlopen(urllib.request.Request(location), timeout=90) as r:
        require(r.status == 200, "artifact download failed")
        raw = r.read(a["size_in_bytes"] + 1)
    require(len(raw) == a["size_in_bytes"] and "sha256:" + digest(raw) == a["digest"], "original artifact identity")
    dest.write_bytes(raw)

def main():
    require(TOKEN, "read-only Actions token required")
    OUT.mkdir(exist_ok=True)
    zdir = OUT / "original-zips"
    zdir.mkdir(exist_ok=True)
    pins = json.loads(PINS.read_text())
    require(pins["session"] == SESSION and pins["run_id"] == RUN and pins["run_attempt"] == ATTEMPT
            and pins["harness_commit"] == HARNESS and pins["source_commit"] == SOURCE, "audit identity")
    require(git("historical", "rev-parse", "HEAD") == HARNESS, "historical checker checkout")
    require(git("inputs", "rev-parse", "HEAD") == SOURCE, "original proof checkout")
    for rel, expected in pins["historical_sha256"].items():
        raw = (PACK / rel).read_bytes()
        require(digest(raw) == expected, "frozen tool changed: " + rel)
        rp = "verification/erdos1052/session-f2f3/h3-grid/resource-batch/" + rel
        fields = git("historical", "ls-tree", HARNESS, "--", rp).split()
        require(len(fields) >= 4 and fields[:2] == ["100644", "blob"]
                and git("historical", "hash-object", "--no-filters", str((PACK / rel).resolve())) == fields[2],
                "original tool Git membership: " + rel)
    run = get_json("/actions/runs/" + str(RUN), "api/original-run.json")
    require(run["id"] == RUN and run["run_attempt"] == ATTEMPT and run["head_sha"] == HARNESS
            and run["head_branch"] == "swarm/problem-Erdos1052.erdos_1052"
            and run["repository"]["id"] == REPO_ID and run["head_repository"]["id"] == REPO_ID
            and run["event"] == "push" and run["status"] == "completed" and run["conclusion"] == "failure"
            and run["path"] == ".github/workflows/erdos1052-h3-batch-f2f3.yml"
            and run["workflow_id"] == 450569871, "original terminal run identity")
    jobs = get_json("/actions/runs/" + str(RUN) + "/attempts/1/jobs?per_page=100", "api/original-jobs.json")
    require(jobs["total_count"] == len(jobs["jobs"]) == 25, "complete job inventory")
    require(all(j["run_id"] == RUN and j["head_sha"] == HARNESS and j["status"] == "completed"
                for j in jobs["jobs"]), "original job bindings")
    arts = get_json("/actions/runs/" + str(RUN) + "/artifacts?per_page=100", "api/original-artifacts.json")
    require(arts["total_count"] == len(arts["artifacts"]) == 72, "complete artifact inventory")
    observed = {a["id"]: a for a in pins["observed_artifacts"]}
    require(len(observed) == 72 and set(observed) == {a["id"] for a in arts["artifacts"]}, "artifact inventory change")
    selected = []
    for a in arts["artifacts"]:
        old = observed[a["id"]]
        require(all(a[k] == old[k] for k in ("id", "name", "size_in_bytes", "digest", "workflow_run"))
                and a["expired"] is False, "artifact metadata pin")
        if re.fullmatch("h3-batch-f2f3-48910875871-1-s[0-9]+-b[01]", a["name"]):
            selected.append(a)
    require(len(selected) == 48, "all original checkpoint ZIPs required")
    for a in sorted(selected, key=lambda a: a["id"]):
        download(a, zdir / (str(a["id"]) + ".zip"))
        print("Authenticated original ZIP", a["id"], a["size_in_bytes"], flush=True)
    cmd = [sys.executable, "-I", str(PACK / "collect.py"), "--request", str(PACK / "request.json"),
           "--input", "inputs", "--api-metadata", str(OUT / "api/original-artifacts.json"),
           "--zip-directory", str(zdir), "--expected-run-id", str(RUN),
           "--expected-attempt", str(ATTEMPT), "--expected-harness-commit", HARNESS,
           "--out", str(OUT / "collection.json")]
    start = time.monotonic()
    with (OUT / "collector.stdout").open("wb") as stdout, (OUT / "collector.stderr").open("wb") as stderr:
        done = subprocess.run(cmd, stdout=stdout, stderr=stderr, timeout=900, check=False)
    require(done.returncode in (0, 1) and (OUT / "collection.json").is_file(), "collector produced no authenticated result")
    c = json.loads((OUT / "collection.json").read_text())
    require(c["run_id"] == str(RUN) and c["run_attempt"] == str(ATTEMPT)
            and c["harness_commit"] == HARNESS and c["source_commit"] == SOURCE
            and c["collector_sha256"] == pins["historical_sha256"]["collect.py"]
            and c["driver_sha256"] == pins["historical_sha256"]["check.py"]
            and c["requested_count"] == 314 and c["all48_checkpoints_present"] is True
            and c["missing_checkpoints"] == [] and len(c["bundles"]) == 48, "collector identity/checkpoint coverage")
    accepted = c["authenticated_indices"]
    failed = [f["index"] for f in c["failures"]]
    require(len(accepted) == len(set(accepted)) == c["authenticated_count"]
            and len(failed) == len(set(failed)) == c["failed_or_unavailable_count"]
            and set(accepted).isdisjoint(failed) and sorted(accepted + failed) == c["requested_indices"]
            and done.returncode == (0 if c["complete_for_requested_scope"] else 1)
            and c["stock_verdict"] is None and c["whole_H3_proved"] is False, "partial result boundary")
    save("collector-command.json", {"argv": cmd, "exit_code": done.returncode,
        "elapsed_seconds": time.monotonic() - start, "stdout_sha256": digest((OUT / "collector.stdout").read_bytes()),
        "stderr_sha256": digest((OUT / "collector.stderr").read_bytes()), "scope": "No new Lean execution."})
    # Preserve all original non-native members exactly, deduplicating identical bytes.
    # The original ZIPs with every native object remain in the audit artifact.
    payloads, bundles, final_states, raw_logs = {}, [], {}, {}
    for a in selected:
        with zipfile.ZipFile(zdir / (str(a["id"]) + ".zip")) as z:
            require(len(z.namelist()) == 1, "checkpoint wrapper")
            archive_raw = z.read(z.namelist()[0])
        with tarfile.open(fileobj=io.BytesIO(archive_raw), mode="r:gz") as t:
            index = json.load(t.extractfile("bundle-index.json"))
            refs = {}
            for member in t.getmembers():
                require(member.isfile() and not member.issym() and not member.islnk(), "nonregular original member")
                if member.name.startswith("native/"):
                    continue
                data = t.extractfile(member).read()
                key = digest(data)
                encoded = base64.b64encode(data).decode()
                require(key not in payloads or payloads[key] == encoded, "digest collision")
                payloads[key] = encoded
                refs[member.name] = {"sha256": key, "bytes": len(data)}
                if member.name.startswith("logs/"):
                    raw_logs[index["binding"]["shard"], member.name] = data
            bundles.append({"artifact_id": a["id"], "artifact_digest": a["digest"], "members": refs})
            if index["block"] == 1:
                final_states[index["binding"]["shard"]] = json.load(t.extractfile("state.json"))
    require(len(final_states) == 24, "final state per shard")
    row_map = {int(i): (shard, row) for shard, state in final_states.items() for i, row in state["rows"].items()}
    require(set(row_map) == set(c["requested_indices"]), "native row-state coverage")
    producer_accepted = sorted(i for i, (_, row) in row_map.items() if row.get("verified"))
    require(producer_accepted == accepted, "producer acceptance differs from independent collector")
    failures = []
    for i in failed:
        shard, row = row_map[i]
        label = "logs/" + row["row"]["module"] + ".compile"
        command = json.loads(raw_logs[shard, label + ".json"]) if (shard, label + ".json") in raw_logs else None
        category = ("RSS_LIMIT" if command and command.get("memory_limit_hit") else
                    "TIMEOUT" if command and command.get("timed_out") else "OTHER_OR_UNAVAILABLE")
        failures.append({"index": i, "shard": shard, "classification": category,
            "collector_failure": next(f for f in c["failures"] if f["index"] == i),
            "original_record": row, "original_compile_command": command,
            "compile_stdout": raw_logs.get((shard, label + ".stdout"), b"").decode(),
            "compile_stderr": raw_logs.get((shard, label + ".stderr"), b"").decode()})
    save("failure-records.json", failures)
    save("accepted-row-records.json", [{"index": i, "shard": row_map[i][0], "original_record": row_map[i][1]} for i in accepted])
    records = {"schema_version": 1, "session": SESSION, "source_run": RUN,
        "scope": "Exact original non-native members; native objects remain in original ZIPs.",
        "bundles": bundles, "payloads_base64_by_sha256": payloads}
    packed = json.dumps(records, sort_keys=True, separators=(",", ":")).encode() + b"\n"
    (OUT / "original-text-records.json.gz").write_bytes(gzip.compress(packed, compresslevel=9, mtime=0))
    summary = {"schema_version": 1, "session": SESSION,
        "status": "AUTHENTICATED_PARTIAL" if failed else "AUTHENTICATED_SELECTED_BATCH",
        "original_run": RUN, "original_run_conclusion": "failure", "harness_commit": HARNESS, "source_commit": SOURCE,
        "original_collector_exit": done.returncode, "newly_authenticated_count": len(accepted),
        "prior_authenticated_packet_count": 528, "cumulative_authenticated_packet_count": 528 + len(accepted),
        "earlier_outside_packet_count": 80, "earlier_outside_packet_scope": "Inherited authenticated exclusions, not replayed here.",
        "total_original_cells": 922, "total_coverage_count": 608 + len(accepted), "remaining_count": len(failed),
        "newly_authenticated_indices": accepted, "remaining_indices": failed,
        "failure_classifications": {k: sum(f["classification"] == k for f in failures) for k in sorted({f["classification"] for f in failures})},
        "all48_original_checkpoints_authenticated": True, "collector_sha256": c["collector_sha256"],
        "collection_sha256": digest((OUT / "collection.json").read_bytes()),
        "new_Lean_execution": False, "whole_H3_proved": False, "stock_verdict": None,
        "new_audit_run": os.environ.get("GITHUB_RUN_ID"), "new_audit_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "new_audit_head": os.environ.get("GITHUB_SHA")}
    save("summary.json", summary)
    save("audit-source.json", {"script_sha256": digest(Path(__file__).read_bytes()), "pins_sha256": digest(PINS.read_bytes()),
        "historical_head": HARNESS, "source_head": SOURCE, "python_version": sys.version,
        "auditor_control_head": git("control", "rev-parse", "HEAD")})
    exports = ["summary.json", "collection.json", "collector-command.json", "collector.stdout", "collector.stderr",
               "failure-records.json", "accepted-row-records.json", "original-text-records.json.gz",
               "audit-source.json", "api/original-run.json", "api/original-jobs.json", "api/original-artifacts.json"]
    manifest = {}
    for name in exports:
        raw = (OUT / name).read_bytes()
        manifest[name] = {"bytes": len(raw), "sha256": digest(raw)}
        data = base64.b64encode(raw).decode()
        chunks = [data[i:i+48000] for i in range(0, len(data), 48000)] or [""]
        for i, chunk in enumerate(chunks):
            print("AUDIT9464_EXPORT " + json.dumps({"path": name, "bytes": len(raw), "sha256": digest(raw),
                "part": i, "parts": len(chunks), "base64": chunk}, separators=(",", ":")), flush=True)
    save("export-manifest.json", manifest)
    print("AUDIT9464_SUMMARY " + json.dumps(summary, separators=(",", ":")), flush=True)
    return 0  # Authentication of a partial outcome succeeded; full H3 remains open.

if __name__ == "__main__":
    raise SystemExit(main())
