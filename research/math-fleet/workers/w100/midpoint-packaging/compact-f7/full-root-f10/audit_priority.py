"""Read the public intake state for the exact kernel-checked midpoint proof."""

import concurrent.futures
import hashlib
import json
import os
import pathlib
import re
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timezone

PROBLEM = "arxiv-2609.07551"
PROOF = f"proofs/{PROBLEM}.lean"
HANDLE = "tharunekam"
SOURCE_SHA256 = "7bbd09343fc7fb6f4d70a9b2549b7024c7271bff10a2ed48829f63934b2f3fa9"
STATEMENT_SHA256 = "6ff69146b8232d6ce33ae69660e924161939da1538c892e91a657b3f6ff2db5a"
SOURCE_BYTES = 1312985
SOURCE = pathlib.Path(__file__).resolve().parent
RESULTS = pathlib.Path("results")
RESULTS.mkdir(exist_ok=True)


def now():
    return datetime.now(timezone.utc).isoformat()


def fetch(entry):
    name, url = entry
    record = {"name": name, "url": url, "started_at": now()}
    headers = {"User-Agent": "W100-midpoint-intake-audit"}
    token = os.environ.get("GH_TOKEN")
    if urllib.parse.urlsplit(url).hostname == "api.github.com" and token:
        headers["Authorization"] = f"Bearer {token}"
    request = urllib.request.Request(url, headers=headers)
    body = b""
    try:
        with urllib.request.urlopen(request, timeout=30) as response:
            record.update(status=response.status, final_url=response.geturl(),
                          content_type=response.headers.get("Content-Type"))
            body = response.read()
    except urllib.error.HTTPError as error:
        record.update(status=error.code, final_url=error.geturl(), error=str(error))
        body = error.read()
    except (OSError, TimeoutError) as error:
        record.update(status=None, error=str(error))
    record.update(finished_at=now(), bytes=len(body),
                  sha256=hashlib.sha256(body).hexdigest())
    (RESULTS / f"{name}.body").write_bytes(body)
    return name, record, body


def read_json(record, body):
    if record["status"] != 200:
        return None
    try:
        return json.loads(body)
    except (ValueError, UnicodeError):
        return None


def desk_state(record, body):
    payload = read_json(record, body)
    if not isinstance(payload, dict) or payload.get("enabled") is not True or payload.get("live") is not True:
        return {"state": "unreadable", "reason": "No live enabled JSON response"}
    earliest = payload.get("earliest")
    if not isinstance(earliest, dict):
        return {"state": "unreadable", "reason": "Missing earliest-path object"}
    if PROOF not in earliest:
        return {"state": "clear", "reason": "Requested path absent from live earliest-path object"}
    return {"state": "existing_submission", "earliest": earliest[PROOF]}


candidate = (SOURCE / f"{PROBLEM}.lean").read_bytes()
assert len(candidate) == SOURCE_BYTES
assert hashlib.sha256(candidate).hexdigest() == SOURCE_SHA256
query = {"view": "earliest", "paths": PROOF}
public_queue = "https://lefttosolve.com/api/queue?"
initial = [
    ("all-authors", public_queue + urllib.parse.urlencode(query)),
    ("own-author", public_queue + urllib.parse.urlencode({**query, "by": HANDLE})),
    ("canonical-head", "https://api.github.com/repos/lefttosolve2/open-math-agents/git/ref/heads/main"),
]
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
    captured = list(pool.map(fetch, initial))
records = {name: record for name, record, _ in captured}
bodies = {name: body for name, _, body in captured}
head_response = read_json(records["canonical-head"], bodies["canonical-head"])
head = head_response.get("object", {}).get("sha") if isinstance(head_response, dict) else None
if not isinstance(head, str) or re.fullmatch(r"[0-9a-f]{40}", head) is None:
    head = None
if head:
    raw = f"https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{head}/"
    canonical = [
        ("canonical-proof", raw + PROOF),
        ("canonical-size-allowances", raw + "tools/large_proofs.txt"),
        ("canonical-checker", raw + "tools/check.sh"),
        ("canonical-linter", raw + "tools/lint.py"),
        ("canonical-statement", raw + f"statements/{PROBLEM}.lean"),
    ]
    with concurrent.futures.ThreadPoolExecutor(max_workers=5) as pool:
        for name, record, body in pool.map(fetch, canonical):
            records[name] = record
            bodies[name] = body

all_authors = desk_state(records["all-authors"], bodies["all-authors"])
own_author = desk_state(records["own-author"], bodies["own-author"])
proof_status = records.get("canonical-proof", {}).get("status")
canonical_proof = "absent" if proof_status == 404 else "present" if proof_status == 200 else "unreadable"
allowance = None
allowance_lines = []
if records.get("canonical-size-allowances", {}).get("status") == 200:
    allowance = 512
    for line in bodies["canonical-size-allowances"].decode("utf-8").splitlines():
        fields = line.split("#", 1)[0].split()
        if len(fields) == 2 and fields[0] == PROBLEM and fields[1].isdigit():
            allowance_lines.append(line)
            allowance = max(allowance, min(int(fields[1]), 4096))
statement_matches = (
    records.get("canonical-statement", {}).get("status") == 200
    and records["canonical-statement"]["sha256"] == STATEMENT_SHA256
)
report = {
    "observed_at": now(),
    "workflow_run": os.environ.get("GITHUB_RUN_ID"),
    "worker_commit": os.environ.get("GITHUB_SHA"),
    "path": PROOF,
    "candidate_sha256": SOURCE_SHA256,
    "candidate_bytes": SOURCE_BYTES,
    "required_allowance_kib": (SOURCE_BYTES + 1023) // 1024,
    "canonical_checker_head": head,
    "canonical_proof": canonical_proof,
    "canonical_allowance_kib": allowance,
    "canonical_allowance_lines": allowance_lines,
    "statement_matches_verified_input": statement_matches,
    "all_author_priority": all_authors,
    "own_author_priority": own_author,
    "full_root_priority_clear": (
        all_authors["state"] == own_author["state"] == "clear"
        and canonical_proof == "absent" and statement_matches
    ),
    "responses": list(records.values()),
}
(RESULTS / "priority.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2), flush=True)
unreadable = [
    all_authors["state"] == "unreadable",
    own_author["state"] == "unreadable",
    canonical_proof == "unreadable",
    allowance is None,
    records.get("canonical-checker", {}).get("status") != 200,
    records.get("canonical-linter", {}).get("status") != 200,
    records.get("canonical-statement", {}).get("status") != 200,
]
if any(unreadable):
    raise SystemExit("Required public observations were unreadable and their responses were archived.")
