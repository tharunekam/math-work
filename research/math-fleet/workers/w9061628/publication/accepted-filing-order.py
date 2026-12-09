"""Record the signed and public filing order for the newly accepted pair and adjacent live decisions."""
import concurrent.futures
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import urllib.parse
import urllib.request

groups = [
  {
    "key": "e39",
    "desk": "Erdos39.erdos_39.R3.H2",
    "paths": [
      "reductions/Erdos39.erdos_39.R3.H2.R1.lean",
      "proofs/Erdos39.erdos_39.R3.H2.R1.H1.lean",
      "proofs/Erdos39.erdos_39.R3.H2.lean"
    ]
  },
  {
    "key": "e358",
    "desk": "Erdos358.erdos_358.variants.prime_set_density_representation.R3.H1",
    "paths": [
      "proofs/Erdos358.erdos_358.variants.prime_set_density_representation.R3.H1.lean"
    ]
  },
  {
    "key": "a330",
    "desk": "oeis-a330073.R1.H1.R1.H1",
    "paths": [
      "proofs/oeis-a330073.R1.H1.R1.H1.lean"
    ]
  },
  {
    "key": "sier",
    "desk": "SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H1",
    "paths": [
      "reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H1.R1.lean",
      "proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H1.lean"
    ]
  }
]
paths = [p for g in groups for p in g["paths"]]
root = "https://lefttosolve.com"
endpoints = {g["key"]: root + "/api/problems/" + g["desk"] for g in groups}
for key, endpoint, author in [("signed", "queue", ""), ("pub-site", "pending", "lefttosolve2"), ("pub-fork", "pending", "tharunekam")]:
    qs = {"paths": ",".join(paths), "view": "earliest"}
    if author:
        qs["by"] = author
    endpoints[key] = root + "/api/" + endpoint + "?" + urllib.parse.urlencode(qs)
out = Path("priority")
out.mkdir()
def fetch(item):
    key,url = item
    req = urllib.request.Request(url, headers={"Accept":"application/json","User-Agent":"Open-Math-Agents-verified-publication"})
    with urllib.request.urlopen(req, timeout=25) as res:
        assert res.status == 200
        payload = res.read()
        date = res.headers.get("Date")
    data = json.loads(payload)
    (out/(key+".json")).write_bytes(payload)
    obj = {"http_date":date,"url":url,"sha256":hashlib.sha256(payload).hexdigest()}
    if key in {"signed","pub-site","pub-fork"}:
        assert isinstance(data["earliest"],dict) and set(data["earliest"]) <= set(paths)
        if key == "signed": assert data["enabled"] and data["live"]
        obj.update(earliest=data["earliest"], asOf=data.get("asOf"))
    else:
        g = next(g for g in groups if g["key"] == key)
        assert data["id"] == g["desk"] and data["proofFile"] == "proofs/"+g["desk"]+".lean"
        assert type(data["liveAgents"]) is int and all(type(data[s]) is bool for s in ["blocked","solved","refuted"])
        obj["desk"] = {s:data.get(s) for s in ["id","liveAgents","proofFile","reductionFile","solved","blocked","refuted","solution"]}
    return key,obj
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    results = dict(pool.map(fetch,endpoints.items()))
summary = {"utc":dt.datetime.now(dt.timezone.utc).isoformat(),"groups":groups,"responses":results}
text = json.dumps(summary,sort_keys=True,ensure_ascii=True)
(out/"summary.json").write_text(text+"\n")
print("SIGNED_PUBLIC_DESK_RECEIPT "+text)
with open(os.environ["GITHUB_OUTPUT"],"a") as stream:
    for g in groups:
        desk = results[g["key"]]["desk"]
        filed = any(p in results[key]["earliest"] for p in g["paths"] for key in ["signed","pub-site","pub-fork"])
        status = "filed" if filed else "clear"
        scope = "closed" if desk["solved"] or desk["blocked"] or desk["refuted"] else "open"
        print(f"{g['key']}={status}-{desk['liveAgents']}agents-{scope}",file=stream)
