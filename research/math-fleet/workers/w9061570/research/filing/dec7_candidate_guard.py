import json
from datetime import datetime, timezone
from pathlib import Path
from urllib.parse import urlencode, quote
from urllib.request import Request, urlopen

BASE = "https://www.lefttosolve.com"
TARGETS = ["mo-164129", "mo-164129.R1.H1", "mo-164129.R1.H2", "mse-69180"]
SUBMISSION = "3d9e2b1472b5d5d9ed2d132e"
ORIGINAL_PAIR = {13067, 13068}
SIGNED = "proofs/mo-361229.R1.H1.lean"
PENDING = "proofs/Erdos30.erdos_30.variants.obryant.lean"

def fetch(path, params=None):
    url = BASE + path
    if params:
        url += "?" + urlencode(params)
    request = Request(url, headers={"User-Agent": "math-work-fleet-public-census/1", "Accept": "application/json"})
    with urlopen(request, timeout=45) as response:
        if response.status != 200:
            raise RuntimeError(str(response.status))
        return json.load(response)

paths = {SIGNED, PENDING}
for target in TARGETS:
    parts = target.split(".R")
    paths.add("proofs/" + parts[0] + ".lean")
    for j in range(1, len(parts)):
        paths.add("proofs/" + ".R".join(parts[:j + 1]) + ".lean")
    paths.add("reductions/" + target + ".R1.lean")
    for c in range(1, 5):
        paths.add("proofs/" + target + ".R1.H" + str(c) + ".lean")
paths.add("statements/mse-69180.lean")
p = {"view":"earliest", "paths":",".join(sorted(paths))}
receipt = {"time":datetime.now(timezone.utc).isoformat(), "paths":sorted(paths),
           "queue":fetch("/api/queue", p), "pending":fetch("/api/pending",dict(p,by="tharunekam")),
           "cards":{}, "card_errors":{}}
for target in TARGETS:
    try:
        receipt["cards"][target] = fetch("/api/problems/" + quote(target, safe="."))
    except Exception as err:
        receipt["card_errors"][target] = str(err)
receipt["prior_submission"] = fetch("/api/submissions/" + SUBMISSION)
receipt["journal"] = fetch("/api/receipts", {"after":13066, "limit":2})
Path("live-filing-guard.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
s=receipt["queue"]
q=s["earliest"]
r=receipt["pending"]["earliest"]
print(json.dumps({"time":receipt["time"],"queue":q,"pending":r,
                  "cards":{k:{x:v.get(x) for x in ("id","solved","refuted","blocked","liveAgents","proofFile")} for k,v in receipt["cards"].items()},
                  "card_errors":receipt["card_errors"]},sort_keys=True))
assert s.get("enabled") and s.get("live") and q.get(SIGNED,{}).get("seq")==38151
assert r.get(PENDING,{}).get("pr")==155509 and receipt["pending"].get("asOf")

def dictionaries(value):
    if isinstance(value, dict):
        yield value
        for item in value.values():
            yield from dictionaries(item)
    elif isinstance(value, list):
        for item in value:
            yield from dictionaries(item)

def exact_rows(original):
    rows = {}
    for item in dictionaries(original):
        if (item.get("seq") in ORIGINAL_PAIR and item.get("submission") == SUBMISSION
                and item.get("handle") == "AlexxRussell"):
            seq = item["seq"]
            if seq in rows and rows[seq] != item:
                raise ValueError("conflicting copies of original ordered receipt")
            rows[seq] = item
    if rows.keys() != ORIGINAL_PAIR:
        raise ValueError("the complete pair of original signed receipts is missing")
    paths_expected = {"statements/mse-69180.lean", "proofs/mse-69180.lean"}
    if {v.get("path") for v in rows.values()} != paths_expected:
        raise ValueError("wrong prior publication paths")
    return rows

batch_rows = exact_rows(receipt["prior_submission"])
journal_rows = exact_rows(receipt["journal"])
for seq, row in batch_rows.items():
    for member in ("seq", "path", "submission", "handle", "gitBlob", "sha256"):
        if not row.get(member) or row[member] != journal_rows[seq].get(member):
            raise ValueError("source mismatch for original signed field " + member)
print(json.dumps({"prior_files": [
    {key: v.get(key) for key in ("seq","path","state","gitBlob","sha256")} for v in batch_rows.values()
], "original_disposition": receipt["prior_submission"].get("status")},sort_keys=True))
