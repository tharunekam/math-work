"""Read public filing-priority indices for three released Erdős 107 packets."""
from datetime import datetime, timezone
import json
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import Request, urlopen

here = Path(__file__).resolve().parent
seed = json.loads((here/"released-erdos107-packets.json").read_bytes())
paths = sorted({path for group in seed["packets"].values() for path in
                list(group["paths"])+["proofs/"+group["target"]+".lean"]})
assert len(paths) == 20
def request(path, params):
    url = "https://www.lefttosolve.com"+path+"?"+urlencode(params)
    with urlopen(Request(url,headers={"Accept":"application/json","User-Agent":"erdos107-publication-audit"}), timeout=35) as response:
        assert response.status == 200
        return json.load(response)
queue = {}
pending = {}
for start in range(0,len(paths),10):
    part = paths[start:start+10]
    params = {"view":"earliest","paths":",".join(part)}
    q = request("/api/queue", params)
    assert q["live"] is True and isinstance(q["earliest"],dict)
    for p,r in q["earliest"].items():
        assert p in part and isinstance(r["seq"],int) and r["seq"]>0 and r["handle"]
        queue[p]=r
    pr = request("/api/pending",params|{"by":"tharunekam"})
    assert isinstance(pr["earliest"],dict)
    for p,r in pr["earliest"].items():
        key = [s for s in part if p==s or p.lower()==Path(s).stem.lower()]
        assert key and isinstance(r["pr"],int) and r["pr"]>0 and r["by"]
        for s in key:
            pending[s]=r
data=dict(checked=datetime.now(timezone.utc).isoformat(),paths=paths,earliest_queue=queue,
          earliest_pr=pending,source="live public signed queue and pull request indices")
Path("released-packets-receipt.json").write_text(json.dumps(data,indent=2)+"\n")
print(json.dumps(data,sort_keys=True),flush=True)
