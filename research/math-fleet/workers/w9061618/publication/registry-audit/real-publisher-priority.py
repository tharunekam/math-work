"""Read fresh authenticated-site publication priority using the native network client."""
import datetime
import hashlib
import json
from pathlib import Path
import urllib.parse
import urllib.request

here=Path(__file__).resolve().parent
out=Path("publish-check")
data=json.loads((out/"canonical-release.json").read_bytes())
cfg=json.loads((here/"physical-groups.json").read_bytes())
paths=sorted(set.union(*(set(g["files"]) for g in cfg.values())))
paths.extend(["reductions/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.H2.R1.lean","proofs/SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R2.H2.R1.H2.R1.H1.lean"])
for name,endpoint,extra in [("signed","queue",{}),("public_other","pending",{"by":"tharunekam"}),("public_including_owner","pending",{"by":"longvvy"})]:
    url="https://www.lefttosolve.com/api/"+endpoint+"?"+urllib.parse.urlencode({"view":"earliest","paths":",".join(paths),**extra})
    request=urllib.request.Request(url,headers={"User-Agent":"open-math-fleet-filing-priority","Accept":"application/json"})
    with urllib.request.urlopen(request,timeout=60) as handle: raw=handle.read()
    value=json.loads(raw)
    assert isinstance(value["earliest"],dict)
    if name == "signed":
        assert value.get("enabled") is True and value.get("live") is True
    (out/(name+".json")).write_bytes(raw)
    data[name]={"observed":datetime.datetime.now(datetime.timezone.utc).isoformat(),"response":value,"sha256":hashlib.sha256(raw).hexdigest()}
    print("FIRST_PARTY",name,json.dumps(value,separators=(",",":")),flush=True)
(out/"canonical-and-priority.json").write_text(json.dumps(data,indent=2)+"\n")
