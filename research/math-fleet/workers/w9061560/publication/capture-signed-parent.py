"""Retrieve and validate the original signed Green reduction receipt by exact path."""
import base64
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from urllib.error import HTTPError, URLError
from urllib.parse import quote, urlencode
from urllib.request import Request, urlopen

PATH = "reductions/Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1.lean"
BLOB = "f38f52e2d00fa28e8c22e147411c0f9253682de4"
DIGEST = "30e73f503d747c696d60e013b7826cc84886ccba4b4a4b940f4d7fac66eabc9d"
CONTROL = "proofs/mo-361229.R1.H1.lean"
BASE = "https://www.lefttosolve.com/api/"
ROOT = Path(__file__).resolve().parent

def read_json(ep):
    req = Request(BASE + ep, headers={"User-Agent": "Mozilla/5.0", "Accept": "application/json"})
    with urlopen(req, timeout=20) as reply:
        data = reply.read(2_000_001)
    if len(data) > 2_000_000:
        raise ValueError("The signed endpoint returned more than 2 MB")
    return data, json.loads(data)

def capture():
    _, q = read_json("queue?" + urlencode({"view": "earliest", "paths": ",".join([PATH, CONTROL])}))
    if not (q.get("enabled") is True and q.get("live") is True and q["earliest"][CONTROL]["seq"] == 38151):
        raise ValueError("The signed-journal positive control failed")
    hit = q["earliest"].get(PATH)
    if not hit:
        return False
    print("ORIGINAL_GREEN_SIGNED_EARLIEST", json.dumps(hit, sort_keys=True), flush=True)
    seq = hit.get("seq")
    if type(seq) is not int or seq < 1:
        raise ValueError("The earliest signed row has no valid sequence")
    journal_raw, page = read_json("receipts?" + urlencode({"after": seq - 1, "limit": 1}))
    lists = [page] if isinstance(page, list) else [v for v in page.values() if isinstance(v, list)]
    matches = [v[0] for v in lists if len(v) == 1 and isinstance(v[0], dict) and v[0].get("seq") == seq and v[0].get("path") == PATH]
    if len(matches) != 1:
        raise ValueError("No unique original journal row matched the earliest sequence and path")
    journal = matches[0]
    if journal.get("handle") != "tharunekam":
        raise ValueError("The original signed row is recorded under another handle")
    if journal.get("gitBlob") != BLOB or journal.get("sha256") != DIGEST:
        raise ValueError("The original signed journal row has different source bytes")
    key = journal.get("submission")
    if not isinstance(key, str) or not re.fullmatch(r"[0-9a-f]{24}", key):
        raise ValueError("The signed journal row has no valid submission ID")
    data, obj = read_json("submissions/" + key)
    if obj.get("id") != key:
        raise ValueError("Submission identity changed between the two original responses")
    target = next((r for r in obj["receipts"] if r["path"] == PATH), None)
    fields = ("seq","path","handle","receivedAt","gitBlob","sha256","submission","sigDigest","prevHash","entryHash")
    if not target or any(target.get(name) != journal.get(name) for name in fields):
        raise ValueError("Immutable journal fields differ between the two original endpoints")
    out = Path(os.environ.get("RUNNER_TEMP", ".")) / "green-original-signed"
    out.mkdir(parents=True, exist_ok=True)
    (out / "site-submission.json").write_bytes(data)
    (out / "site-journal.json").write_bytes(journal_raw)
    (out / "earliest.json").write_text(json.dumps(hit, sort_keys=True, indent=2) + "\n")
    checked = subprocess.run(["node", str(ROOT / "verify-signed-file.cjs"),
        str(out / "site-submission.json"), PATH, BLOB, DIGEST], check=True, capture_output=True)
    (out / "verified.json").write_bytes(checked.stdout)
    print("ORIGINAL_GREEN_SIGNED_VERIFIED", checked.stdout.decode().strip(), flush=True)
    size = 2304
    n = (len(data) + size - 1) // size
    print("ORIGINAL_GREEN_SIGNED_ENVELOPE", key, len(data), hashlib.sha256(data).hexdigest(), n, flush=True)
    for i in range(n):
        print("ORIGINAL_GREEN_SIGNED_PART", i, base64.b64encode(data[i*size:(i+1)*size]).decode(), flush=True)
    return True

if __name__ == "__main__":
    # Every request is public GET. A fresh earliest response is required for each attempt.
    for attempt in range(31):
        try:
            if capture():
                break
            print(datetime.datetime.now(datetime.timezone.utc).isoformat(), "No signed row for the exact reduction", flush=True)
        except (HTTPError, URLError, TimeoutError) as e:
            print(datetime.datetime.now(datetime.timezone.utc).isoformat(), "Original service temporarily unavailable", type(e).__name__, flush=True)
        if attempt == 30:
            sys.exit("No matching signed receipt was recovered in this check")
        time.sleep(60)
