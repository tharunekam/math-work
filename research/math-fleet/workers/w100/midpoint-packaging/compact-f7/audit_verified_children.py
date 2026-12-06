"""Read the signed desk and canonical paths for the current midpoint candidate and its checked dependencies."""

import concurrent.futures
import hashlib
import json
import os
import pathlib
import re
import sys
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timezone

root = pathlib.Path(__file__).resolve().parent
results = pathlib.Path("results", "verified-children-priority")
results.mkdir(parents=True, exist_ok=True)
manifest = json.loads((root / "registered-proof-tree.json").read_bytes())
registered = {entry["path"]: entry for entry in manifest["files"]}
default_paths = [
    "reductions/arxiv-2609.07551.R1.lean",
    "reductions/arxiv-2609.07551.R1.H1.R1.lean",
    "proofs/arxiv-2609.07551.R1.H3.lean",
    "reductions/arxiv-2609.07551.R1.H2.R1.lean",
]
paths = sys.argv[1:] or default_paths
if not paths or len(paths) > 8 or len(set(paths)) != len(paths):
    raise ValueError("Expected one to eight distinct registered paths")
handle = "tharunekam"
base = "https://lefttosolve.com/api/queue?"
query = {"view": "earliest", "paths": ",".join(paths)}
repo = "lefttosolve2/open-math-agents"


def now():
    return datetime.now(timezone.utc).isoformat()


def fetch(item):
    name, url = item
    started = now()
    request = urllib.request.Request(url, headers={"User-Agent": "W100-midpoint-signed-priority"})
    try:
        with urllib.request.urlopen(request, timeout=25) as response:
            status = response.status
            content = response.read()
    except urllib.error.HTTPError as error:
        status, content = error.code, error.read()
    except OSError as error:
        status, content = None, repr(error).encode()
    (results / (name + ".body")).write_bytes(content)
    return name, content, {"url": url, "status": status, "at": started, "finished_at": now(),
                           "sha256": hashlib.sha256(content).hexdigest(), "bytes": len(content)}


def run_batch(queries):
    with concurrent.futures.ThreadPoolExecutor(max_workers=5) as pool:
        return dict((name, (content, record)) for name, content, record in pool.map(fetch, queries))


def viewed_json(response):
    body, record = response
    if record["status"] == 200:
        try:
            return json.loads(body)
        except (ValueError, UnicodeError):
            pass
    return None


def priority(response, path):
    value = viewed_json(response)
    if (not isinstance(value, dict) or value.get("enabled") is not True
        or value.get("live") is not True or not isinstance(value.get("earliest"), dict)):
        return {"state": "unreadable"}
    first = value["earliest"]
    return {"state": "filed", "first": first[path]} if path in first else {"state": "clear"}


def open_pr(response, path):
    value = viewed_json(response)
    if not isinstance(value, dict) or not isinstance(value.get("earliest"), dict):
        return {"state": "unreadable"}
    entries = value["earliest"]
    key = path.split("/", 1)[1].removesuffix(".lean")
    earlier = entries.get(path, entries.get(key))
    return {"state": "clear"} if earlier is None else {"state": "filed", "first": earlier}


for path in paths:
    data = (root / pathlib.PurePosixPath(path).name).read_bytes()
    assert hashlib.sha256(data).hexdigest() == registered[path]["sha256"]
responses = run_batch([
    ("all", base + urllib.parse.urlencode(query)),
    ("excluding-handle", base + urllib.parse.urlencode({**query, "by": handle})),
    ("open-pr-all", "https://lefttosolve.com/api/pending?" + urllib.parse.urlencode(query)),
    ("open-pr-others", "https://lefttosolve.com/api/pending?" + urllib.parse.urlencode({**query, "by": handle})),
    ("original-receipt", "https://www.lefttosolve.com/r/44532"),
    ("canonical-head", "https://api.github.com/repos/" + repo + "/git/ref/heads/main"),
    ("competing-pr", "https://api.github.com/repos/" + repo + "/pulls/202481"),
    ("competing-pr-files", "https://api.github.com/repos/" + repo + "/pulls/202481/files?per_page=100"),
])
head_response = viewed_json(responses["canonical-head"]) or {}
head = head_response.get("object", {}).get("sha", "")
if re.fullmatch(r"[0-9a-f]{40}", head):
    raw = "https://raw.githubusercontent.com/" + repo + "/" + head + "/"
    responses.update(run_batch(
        [("canonical-" + str(i), raw + path) for i, path in enumerate(paths)]
        + [("statement", raw + manifest["catalog"])]
    ))
rows = {}
for i, path in enumerate(paths):
    source = registered[path]
    record = responses.get("canonical-" + str(i), (None, {}))[1]
    status = record.get("status")
    rows[path] = {
        "local_sha256": source["sha256"], "bytes": source["utf8_bytes"], "parent": source["parent"],
        "signed_all": priority(responses["all"], path), "signed_excluding_handle": priority(responses["excluding-handle"], path),
        "open_pull_requests": open_pr(responses["open-pr-all"], path),
        "open_pull_requests_with_by_handle": open_pr(responses["open-pr-others"], path),
        "canonical": "absent" if status == 404 else "present" if status == 200 else "unreadable",
        "canonical_sha256": record.get("sha256") if status == 200 else None,
    }
pr = viewed_json(responses["competing-pr"])
files = viewed_json(responses["competing-pr-files"])
pr_info = {"state": "unreadable"}
if (isinstance(pr, dict) and pr.get("number") == 202481 and isinstance(files, list)
        and len(files) == pr.get("changed_files") and all(isinstance(f, dict) and "filename" in f for f in files)):
    pr_info = {"state": pr.get("state"), "opened_at": pr.get("created_at"), "merged_at": pr.get("merged_at"),
               "head": pr.get("head", {}).get("sha"), "author": pr.get("user", {}).get("login"),
               "filenames": [f["filename"] for f in files]}
statement = responses.get("statement", (None, {}))[1]
report = {
    "observed_at": now(), "worker_commit": os.environ.get("GITHUB_SHA"),
    "canonical_head": head, "statement_matches": statement.get("status") == 200
        and statement.get("sha256") == manifest["catalog_sha256"],
    "entries": rows, "competing_pr_202481": pr_info, "responses": {key: record for key, (_, record) in responses.items()},
}
(results / "priority.json").write_bytes((json.dumps(report, indent=2) + "\n").encode())
print(json.dumps(report, indent=2), flush=True)
