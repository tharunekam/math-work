"""Read the public signed and PR filing priorities before a released fleet batch is posted."""
from datetime import datetime, timezone
import json
from pathlib import Path
import time
from urllib.parse import urlencode
from urllib.request import Request, urlopen

paths = json.loads(Path(__file__).with_name("signed-batch-paths.json").read_bytes())
assert len(paths) == len(set(paths))
queue, pending = {}, {}
report = {"asked":paths, "signed":queue, "other_open_prs":pending, "queries":[]}
for first in range(0,len(paths),13):
    part = paths[first:first+13]
    for endpoint, output in (("/api/queue",queue),("/api/pending",pending)):
        params = {"view":"earliest","paths":",".join(part)}
        if endpoint == "/api/pending":
            params["by"] = "tharunekam"
        url = "https://www.lefttosolve.com"+endpoint+"?"+urlencode(params)
        request = Request(url,headers={"Accept":"application/json","User-Agent":"fleet-publication-audit"})
        with urlopen(request,timeout=35) as response:
            assert response.status == 200
            raw = json.load(response)
            moment = datetime.now(timezone.utc).isoformat()
            report["queries"].append({"endpoint":endpoint,"paths":part,"received":moment,
                                       "date":response.headers.get("Date"),"response":raw})
        if endpoint == "/api/queue":
            assert raw["live"] is True
        assert isinstance(raw["earliest"],dict)
        for key, row in raw["earliest"].items():
            matches = [p for p in part if p==key or Path(p).stem.lower()==key.lower()]
            assert matches and isinstance(row,dict)
            if endpoint == "/api/queue":
                assert isinstance(row["seq"],int) and row["seq"]>0 and row["handle"]
            else:
                assert isinstance(row["pr"],int) and row["pr"]>0 and row["by"]
            for path in matches:
                output[path] = row
        time.sleep(2)
report["finished"] = datetime.now(timezone.utc).isoformat()
Path("signed-batch-priority.json").write_text(json.dumps(report,indent=2)+"\n")
print("VERIFIED_LIVE_PRIORITIES "+json.dumps(report,sort_keys=True),flush=True)
