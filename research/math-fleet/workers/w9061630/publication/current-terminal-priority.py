import concurrent.futures
import datetime
import json
import pathlib
import urllib.parse
import urllib.request

paths = [
  "proofs/Erdos358.erdos_358.variants.prime_set_density_representation.R3.H1.lean",
  "reductions/Erdos358.erdos_358.variants.prime_set_density_representation.R3.H1.R1.lean",
  "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.lean",
  "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H4.lean",
  "reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean",
  "reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean",
  "reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.lean",
  "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.lean"
]
root = "https://www.lefttosolve.com/api/"
out = pathlib.Path("filing")
out.mkdir(exist_ok=True)
opts = {"view":"earliest","paths":",".join(paths)}
requests = [
    ("signed","queue?"+urllib.parse.urlencode(opts)),
    ("public-other","pending?"+urllib.parse.urlencode(dict(opts,by="tharunekam"))),
    ("public-including-owner","pending?"+urllib.parse.urlencode(dict(opts,by="longvvy"))),
    ("erdos358-desk","problems/Erdos358.erdos_358.variants.prime_set_density_representation.R3.H1"),
]

def read(item):
    name, path = item
    request = urllib.request.Request(root+path,headers={"User-Agent":"open-math-fleet-live-intake"})
    with urllib.request.urlopen(request, timeout=70) as response:
        raw = response.read()
    value = json.loads(raw)
    if name=="erdos358-desk":
        assert value.get("id")=="Erdos358.erdos_358.variants.prime_set_density_representation.R3.H1"
        printable={k:value.get(k) for k in ("solved","refuted","blocked","liveAgents")}
    else:
        assert isinstance(value.get("earliest"),dict)
        printable=value
    print(name, json.dumps(printable,ensure_ascii=True), flush=True)
    (out/(name+".json")).write_bytes(raw)
    (out/(name+".metadata.json")).write_text(json.dumps({"url":root+path,"observed":datetime.datetime.now(datetime.timezone.utc).isoformat()},indent=2)+"\n",encoding="utf-8")

with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    list(pool.map(read,requests))
