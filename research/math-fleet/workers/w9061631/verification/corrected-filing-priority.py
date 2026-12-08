"""Read the original site's signed queue, both public views, and the three desks."""
import concurrent.futures
import datetime
import json
import pathlib
import urllib.parse
import urllib.request

PATHS = [
  "reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H1.R1.lean",
  "proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H1.R1.H1.lean",
  "proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.lean",
  "reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.lean",
  "reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R2.lean",
  "reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R3.lean",
  "reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R4.lean",
  "proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.H2.lean",
  "reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.H2.R1.lean",
  "reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.H2.R2.lean",
  "reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.H2.R3.lean",
  "reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.H2.R4.lean",
  "proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3.lean",
  "reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3.R1.lean",
  "reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3.R2.lean",
  "reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3.R3.lean",
  "reductions/Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3.R4.lean",
  "proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.H1.lean",
  "proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.H2.R1.H1.lean"
]
DESKS = [
  "SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2",
  "SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.H2",
  "Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3"
]
ROOT = "https://www.lefttosolve.com/api/"
OUTPUT = pathlib.Path("filing")
OUTPUT.mkdir(exist_ok=True)
opts = {"view": "earliest", "paths": ",".join(PATHS)}
requests = [
    ("signed", "queue?" + urllib.parse.urlencode(opts), None),
    ("public-other", "pending?" + urllib.parse.urlencode(dict(opts, by="tharunekam")), None),
    ("public-including-owner", "pending?" + urllib.parse.urlencode(dict(opts, by="longvvy")), None),
] + [("desk-" + str(i), "problems/" + urllib.parse.quote(desk), desk)
     for i, desk in enumerate(DESKS)]

def read(row):
    name, path, desk = row
    req = urllib.request.Request(ROOT + path, headers={"User-Agent": "open-math-fleet-live-intake"})
    with urllib.request.urlopen(req, timeout=75) as response:
        raw = response.read()
        status = response.status
    now = datetime.datetime.now(datetime.timezone.utc).isoformat()
    value = json.loads(raw)
    if desk is None:
        assert isinstance(value.get("earliest"), dict), name
        report = value
    else:
        assert value.get("id") == desk, (desk, value.get("id"))
        report = {key:value.get(key) for key in ("id","solved","refuted","blocked","liveAgents")}
    print(name, now, json.dumps(report, ensure_ascii=True), flush=True)
    (OUTPUT/(name + ".json")).write_bytes(raw)
    (OUTPUT/(name + ".metadata.json")).write_text(
        json.dumps({"url": ROOT + path, "observed": now, "http": status}, indent=2) + "\n",
        encoding="utf-8")

(OUTPUT/"scope.json").write_text(json.dumps({"files":PATHS,"desks":DESKS},indent=2)+"\n", encoding="utf-8")
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
    list(pool.map(read, requests))
