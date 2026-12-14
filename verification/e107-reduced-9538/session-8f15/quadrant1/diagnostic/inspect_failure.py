"""Read only the hash-pinned original failed Q1 artifact; execute no artifact code."""
import hashlib
import io
import json
import os
from pathlib import PurePosixPath
import stat
import sys
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPO = "tharunekam/math-work"
RUN = 49231653350
JOB = 151456742613
HEAD = "c92a81f6c153400c0da28f377b659188f7f82808"
ARTIFACT = 16725054449
EXPECTED_BYTES = 18008446
EXPECTED_SHA = "ccde8a9bc6dd567cc2f73155b5023cc05c941a253c950362f2c4c0a10c264532"
API = "https://api.github.com/repos/" + REPO
PREFIX = "_temp/quadrant1-result/"

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, response, code, message, headers, new_url):
        return None

def need(ok, message):
    if not ok:
        raise ValueError(message)

def api_request(path):
    need(path.startswith(API + "/"), "API path outside the pinned repository")
    request = urllib.request.Request(path, headers={
        "Authorization": "Bearer " + os.environ["GH_TOKEN"],
        "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "e107-q1-diagnostic-sess-20261214-0409-8f15",
    })
    return urllib.request.build_opener(NoRedirect()).open(request, timeout=45)

def get_json(path):
    with api_request(path) as response:
        raw = response.read(2000000)
    return json.loads(raw)

def diagnostic():
    run = get_json(API + "/actions/runs/" + str(RUN))
    jobs = get_json(API + "/actions/runs/" + str(RUN) + "/jobs?filter=all&per_page=100")
    artifact = get_json(API + "/actions/artifacts/" + str(ARTIFACT))
    need(run["id"] == RUN and run["run_attempt"] == 1 and run["head_sha"] == HEAD
         and run["status"] == "completed" and run["conclusion"] == "failure",
         "Original failed run identity differs")
    matched = [j for j in jobs["jobs"] if j["id"] == JOB]
    need(len(matched) == 1 and matched[0]["run_id"] == RUN
         and matched[0]["name"] == "quadrant1-strict-integration"
         and matched[0]["conclusion"] == "failure", "Original failed job identity differs")
    need(artifact["id"] == ARTIFACT and artifact["expired"] is False
         and artifact["name"] == "e107-quadrant1-8f15-49231653350-1"
         and artifact["size_in_bytes"] == EXPECTED_BYTES
         and artifact["digest"] == "sha256:" + EXPECTED_SHA
         and artifact["workflow_run"]["id"] == RUN
         and artifact["workflow_run"]["head_sha"] == HEAD, "Original artifact identity differs")
    try:
        response = api_request(API + "/actions/artifacts/" + str(ARTIFACT) + "/zip")
    except urllib.error.HTTPError as error:
        need(error.code in (301, 302, 303, 307, 308), "Original artifact redirect failed")
        location = error.headers.get("Location", "")
        parsed = urllib.parse.urlparse(location)
        host = parsed.hostname or ""
        need(parsed.scheme == "https" and not parsed.username and not parsed.password
             and any(host.endswith(suffix) for suffix in
                     (".blob.core.windows.net", ".amazonaws.com", ".githubusercontent.com")),
             "Unexpected artifact storage host")
        # Deliberately create a new request without any repository credentials.
        response = urllib.request.urlopen(urllib.request.Request(location, headers={
            "User-Agent": "e107-q1-diagnostic-sess-20261214-0409-8f15",
        }), timeout=45)
    data = bytearray()
    with response:
        while True:
            chunk = response.read(1048576)
            if not chunk:
                break
            data.extend(chunk)
            need(len(data) <= EXPECTED_BYTES, "Original archive exceeds its exact bound")
    need(len(data) == EXPECTED_BYTES and hashlib.sha256(data).hexdigest() == EXPECTED_SHA,
         "Original archive byte identity differs")
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        entries = archive.infolist()
        need(len({i.filename for i in entries}) == len(entries), "Duplicate ZIP member")
        need(sum(i.file_size for i in entries) < 1000000000, "Unexpected expanded ZIP size")
        for entry in entries:
            path = PurePosixPath(entry.filename.rstrip("/"))
            need(not path.is_absolute() and ".." not in path.parts
                 and "\\" not in entry.filename and not stat.S_ISLNK(entry.external_attr >> 16),
                 "Unsafe original ZIP member")
        names = {i.filename for i in entries if not i.is_dir()}
        def read(name, cap=1000000):
            need(name in names and archive.getinfo(name).file_size <= cap,
                 "Missing or oversized diagnostic member: " + name)
            return archive.read(name)
        raw_summary = read(PREFIX + "summary.json")
        summary = json.loads(raw_summary)
        need(summary.get("github_sha") == HEAD and str(summary.get("github_run_id")) == str(RUN),
             "Failed summary origin differs")
        selected = {}
        for name in ("_temp/quadrant1-setup/driver.stdout",
                     "_temp/quadrant1-setup/driver.stderr",
                     "_temp/quadrant1-setup/fc107.stdout",
                     "_temp/quadrant1-setup/fc107.stderr"):
            if name in names:
                raw = read(name, 4000000)
                selected[name] = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
                                  "text_prefix": raw[:16000].decode("utf-8", "replace"),
                                  "truncated": len(raw) > 16000}
        command_rows = summary.get("commands", [])
        for command in command_rows:
            if command.get("exit_code") != 0 or command is command_rows[-1]:
                for key in ("stdout", "stderr", "resources"):
                    relative = command.get(key)
                    if relative:
                        path = PurePosixPath(relative)
                        need(not path.is_absolute() and ".." not in path.parts
                             and "\\" not in relative, "Unsafe command stream path")
                        member = PREFIX + relative
                        if member in names:
                            raw = read(member, 4000000)
                            selected[member] = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
                                                "text_prefix": raw[:24000].decode("utf-8", "replace"),
                                                "truncated": len(raw) > 24000}
        result = {
            "schema": "e107-quadrant1-failure-diagnostic-v1",
            "session": "sess-20261214-0409-8f15",
            "original_run": RUN, "original_job": JOB, "original_head": HEAD,
            "original_artifact": ARTIFACT, "original_zip_bytes": len(data),
            "original_zip_sha256": hashlib.sha256(data).hexdigest(),
            "summary_sha256": hashlib.sha256(raw_summary).hexdigest(),
            "summary_keys": sorted(summary),
            "summary": {k: summary[k] for k in ("schema", "complete", "failure", "mode",
                        "rebuild_modules", "shared_family_equal", "native", "commands",
                        "driver_checkout_commit", "github_sha", "runtime",
                        "quadrant1_closed", "exact_type_examples", "public_axiom_reports") if k in summary},
            "selected_raw_streams": selected,
            "new_lean_execution": False, "proof_acceptance": False,
        }
        print("E107_Q1_FAILURE_DIAGNOSTIC " + json.dumps(result, separators=(",", ":")))

if __name__ == "__main__":
    try:
        diagnostic()
    except Exception as error:
        # Avoid emitting credentials, signed download URLs or request objects.
        print("E107_Q1_DIAGNOSTIC_ERROR " + json.dumps({
            "type": type(error).__name__,
            "reason": str(error) if isinstance(error, ValueError) else "Network or decoding operation failed",
            "http_status": getattr(error, "code", None),
            "proof_acceptance": False,
        }))
        sys.exit(1)
