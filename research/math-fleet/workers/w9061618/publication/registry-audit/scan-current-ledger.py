"""Read first-party filing priority for the complete active manifest and current submissions."""
import concurrent.futures
import datetime
import json
import pathlib
import time
import urllib.parse
import urllib.request

base = "https://www.lefttosolve.com/api/"
root = pathlib.Path("fleet-receipts")
root.mkdir(exist_ok=True)
priority = [
  "reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H1.R1.lean",
  "proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R2.H1.R1.H1.lean",
  "reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean",
  "reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.lean",
  "reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.lean",
  "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.lean",
  "proofs/opg-exact-colorings-of-graphs.R2.H2.R1.H2.lean",
  "proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.H2.lean",
  "reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.H2.R1.lean",
  "proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.H2.R1.H1.lean",
  "reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.lean",
  "proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.H1.lean"
]
manifest = json.loads(pathlib.Path("verification/oma-publication/ready.json").read_text(encoding="utf-8"))
paths = sorted({x["path"] for x in manifest["files"]} - set(priority))
assert len(paths) + len(priority) >= 150

def query(prefix, batch):
    all_views = {}
    for name, endpoint, owner in (("signed","queue",None),("public-other","pending","tharunekam"),("public-including-owner","pending","longvvy")):
        params = {"paths":",".join(batch),"view":"earliest"}
        if owner:
            params["by"] = owner
        url = base + endpoint + "?" + urllib.parse.urlencode(params)
        req = urllib.request.Request(url,headers={"User-Agent":"math-fleet-signed-reconciliation"})
        for attempt in range(3):
            try:
                with urllib.request.urlopen(req,timeout=45) as res:
                    data = res.read()
                break
            except OSError:
                if attempt == 2:
                    raise
                time.sleep(2**attempt)
        resp = json.loads(data)
        assert isinstance(resp.get("earliest"),dict)
        if name=="signed":
            assert resp.get("live") and resp.get("enabled")
        assert set(resp["earliest"]) <= set(batch)
        (root/(prefix+"-"+name+".json")).write_bytes(data)
        all_views[name] = resp["earliest"]
    print("FILING "+prefix+" "+json.dumps(all_views,separators=(",",":")),flush=True)
    return all_views

units = [("urgent",priority)] + [(f"registry-{i//10:02}",paths[i:i+10]) for i in range(0,len(paths),10)]
# Preserve the near-filing snapshot even if a later unrelated batch is unavailable.
first = query(*units[0])
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
    results = dict(zip([u[0] for u in units[1:]],pool.map(lambda u:query(*u),units[1:])))
results["urgent"] = first
out = {"observed":datetime.datetime.now(datetime.timezone.utc).isoformat(),"manifest_commit":"9051e712dde6033249c51b0131ad0f718852a832","manifest_entries":len(manifest["files"]),"checked":sum(len(u[1]) for u in units),"urgent_paths":priority,"views":results}
(root/"summary.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
