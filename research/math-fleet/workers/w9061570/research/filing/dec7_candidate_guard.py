import json
from datetime import datetime, timezone
from pathlib import Path
from urllib.parse import urlencode, quote
from urllib.request import Request, urlopen

BASE = "https://www.lefttosolve.com"
TARGETS = [
    "OeisA231830.conjecture.R2.H1.R1.H2",
    "oeis-a134143.R1.H1",
    "oeis-a202650.R1.H1",
]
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
p = {"view":"earliest", "paths":",".join(sorted(paths))}
receipt = {"time":datetime.now(timezone.utc).isoformat(), "paths":sorted(paths),
           "queue":fetch("/api/queue", p), "pending":fetch("/api/pending",dict(p,by="tharunekam")),
           "cards":{}, "card_errors":{}}
for target in TARGETS:
    try:
        receipt["cards"][target] = fetch("/api/problems/" + quote(target, safe="."))
    except Exception as err:
        receipt["card_errors"][target] = str(err)
Path("live-filing-guard.json").write_text(json.dumps(receipt,sort_keys=True,indent=2)+"\n")
s=receipt["queue"]
q=s["earliest"]
r=receipt["pending"]["earliest"]
print(json.dumps({"time":receipt["time"],"queue":q,"pending":r,
                  "cards":{k:{x:v.get(x) for x in ("id","solved","refuted","blocked","liveAgents","proofFile")} for k,v in receipt["cards"].items()},
                  "card_errors":receipt["card_errors"]},sort_keys=True))
assert s.get("enabled") and s.get("live") and q.get(SIGNED,{}).get("seq")==38151
assert r.get(PENDING,{}).get("pr")==155509 and receipt["pending"].get("asOf")
