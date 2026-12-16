"""Record exact prior filings for the Erdős 39 finite-window reduction and compactness step."""
import concurrent.futures
import datetime as dt
import hashlib
import json
from pathlib import Path
import time
import urllib.parse
import urllib.request

ROOT = "https://lefttosolve.com"
PARENT = "Erdos39.erdos_39.R3.H2"
PATHS = [
    f"proofs/{PARENT}.lean",
    f"reductions/{PARENT}.R1.lean",
    f"proofs/{PARENT}.R1.H1.lean",
]
out = Path("priority")
out.mkdir(exist_ok=True)
params = {"view": "earliest", "paths": ",".join(PATHS)}
urls = {
    "signed": ROOT + "/api/queue?" + urllib.parse.urlencode(params),
    "pending-upstream": ROOT + "/api/pending?" + urllib.parse.urlencode(dict(params, by="lefttosolve2")),
    "pending-fork": ROOT + "/api/pending?" + urllib.parse.urlencode(dict(params, by="tharunekam")),
    "parent-desk": ROOT + "/api/problems/" + PARENT,
}

def observe(item):
    name, url = item
    last = None
    for delay in (0, 2, 5):
        if delay:
            time.sleep(delay)
        try:
            req = urllib.request.Request(url, headers={
                "Accept": "application/json", "User-Agent": "open-math-agents-erdos39-filing-check/1"})
            with urllib.request.urlopen(req, timeout=25) as response:
                assert response.status == 200, response.status
                raw = response.read()
                http_date = response.headers.get("Date")
            doc = json.loads(raw)
            pin = {"url": url, "httpDate": http_date, "bytes": len(raw),
                   "sha256": hashlib.sha256(raw).hexdigest()}
            if name == "parent-desk":
                assert doc["id"] == PARENT and doc["proofFile"] == PATHS[0], doc
                assert all(type(doc[k]) is bool for k in ("solved", "blocked", "refuted")), doc
                assert type(doc["liveAgents"]) is int, doc
                pin["desk"] = {k:doc.get(k) for k in
                               ("id","kind","proofFile","solved","blocked","refuted","solution","liveAgents")}
            else:
                hits = doc["earliest"]
                assert isinstance(hits, dict) and set(hits) <= set(PATHS), doc
                assert all(isinstance(x, dict) and x for x in hits.values()), doc
                if name == "signed":
                    assert doc["live"] is True, doc
                pin["earliest"] = hits
                pin["asOf"] = doc.get("asOf")
            (out / (name + ".json")).write_bytes(raw)
            return name, pin
        except Exception as exc:
            last = repr(exc)
    return name, {"url":url, "error":last}

with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    results = dict(pool.map(observe, urls.items()))
records = {"observedUtc":dt.datetime.now(dt.UTC).isoformat(), "paths":PATHS, "results":results}
(out / "summary.json").write_text(json.dumps(records, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")
print("E39_PRIORITY " + json.dumps(records, sort_keys=True, ensure_ascii=False))
if any("error" in item for item in results.values()):
    raise SystemExit(1)
