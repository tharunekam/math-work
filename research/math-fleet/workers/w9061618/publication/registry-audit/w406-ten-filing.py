import concurrent.futures
import datetime
import json
import pathlib
import urllib.parse
import urllib.request

paths = [
  "reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean",
  "reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean",
  "reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.lean",
  "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.lean",
  "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.lean",
  "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H4.lean",
  "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.lean",
  "reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.lean",
  "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.lean",
  "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4.lean",
  "reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H1.R1.lean",
  "proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H1.R1.H1.lean"
]
out = pathlib.Path("result")
out.mkdir(exist_ok=True)
base = "https://www.lefttosolve.com/api/"
opts = {"view":"earliest","paths":",".join(paths)}
queries = [("signed","queue?"+urllib.parse.urlencode(opts))]
for author in ("tharunekam","longvvy"):
    queries.append(("pending-excluding-"+author,"pending?"+urllib.parse.urlencode(dict(opts,by=author))))

def read(pair):
    name, route = pair
    url = base+route
    req = urllib.request.Request(url,headers={"User-Agent":"open-math-fleet-filing-priority"})
    with urllib.request.urlopen(req,timeout=50) as resp:
        value = json.load(resp)
    assert isinstance(value.get("earliest"),dict)
    print(name, json.dumps(value,ensure_ascii=False), flush=True)
    entry={"url":url,"observed_at":datetime.datetime.now(datetime.timezone.utc).isoformat(),"body":value}
    (out/(name+".json")).write_text(json.dumps(entry,indent=2)+"\n")

with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
    list(pool.map(read,queries))
