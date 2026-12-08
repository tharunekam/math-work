"""Read the public filing order and desks for the requested proof and three independent publication candidates."""
import concurrent.futures
import datetime as dt
import hashlib
import json
from pathlib import Path
import sys
import time
import urllib.parse
import urllib.request

manifest = json.loads(Path(sys.argv[1]).read_text())
paths = [row["target"] for row in manifest["proofs"]]
assert len(paths) == len(set(paths)) == 4
root = "https://lefttosolve.com"
encoded = {"view": "earliest", "paths": ",".join(paths)}
calls = {
    "signed": root + "/api/queue?" + urllib.parse.urlencode(encoded),
    "public-own": root + "/api/pending?" + urllib.parse.urlencode(dict(encoded, by="lefttosolve2")),
    "public-other": root + "/api/pending?" + urllib.parse.urlencode(dict(encoded, by="tharunekam")),
}
for i, path in enumerate(paths):
    calls["desk-" + str(i)] = root + "/api/problems/" + path.removeprefix("proofs/").removesuffix(".lean")
out = Path("publication-priorities")
out.mkdir(exist_ok=True)

def read(label, url):
    last = None
    for delay in (0, 2, 5):
        time.sleep(delay)
        try:
            request = urllib.request.Request(url, headers={"Accept": "application/json", "User-Agent": "open-math-agents-receipt-reconciliation/1"})
            with urllib.request.urlopen(request, timeout=25) as response:
                assert response.status == 200
                raw = response.read()
                data = json.loads(raw)
                http_date = response.headers.get("Date")
            (out / (label + ".json")).write_bytes(raw)
            observed = {"url": url, "http_date": http_date, "sha256": hashlib.sha256(raw).hexdigest()}
            if label.startswith("desk-"):
                i = int(label[5:])
                assert data["proofFile"] == paths[i] and data["kind"] == "step"
                assert type(data["liveAgents"]) is int
                assert all(isinstance(data[k], bool) for k in ["solved", "blocked", "refuted"])
                observed["desk"] = {k:data.get(k) for k in ["id", "kind", "solved", "blocked", "refuted", "solution", "liveAgents", "proofFile"]}
            else:
                hit = data["earliest"]
                assert isinstance(hit, dict) and set(hit) <= set(paths)
                assert all(isinstance(v,dict) and v for v in hit.values())
                if label == "signed": assert data["live"] is True
                observed["earliest"] = hit
                observed["asOf"] = data.get("asOf")
            return observed
        except Exception as error:
            last = repr(error)
    return {"url":url,"error":last}

with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    futures = {key:pool.submit(read,key,url) for key,url in calls.items()}
    results = {key:f.result() for key,f in futures.items()}
summary = {"utc":dt.datetime.now(dt.UTC).isoformat(),"paths":paths,"responses":results}
(out / "summary.json").write_text(json.dumps(summary,indent=2) + "\n")
print(json.dumps(summary, sort_keys=True))
if any("error" in item for item in results.values()): sys.exit(1)
