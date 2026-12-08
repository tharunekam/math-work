"""Read all-author signed and pending filing priority for the exact proposed W382 interval reduction."""
import datetime
import json
import pathlib
import urllib.parse
import urllib.request

root="Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H1.R3.H2.R1.H1.R2"
paths=["reductions/"+root+".lean","proofs/"+root+".H3.lean"]
paths.extend("reductions/"+root+".H3.R"+str(i)+".lean" for i in range(1,5))
paths.extend("proofs/"+root+".H3.R1.H"+str(i)+".lean" for i in range(1,4))
out=pathlib.Path("end-rank-authorities");out.mkdir(exist_ok=True)
summary={"observed":datetime.datetime.now(datetime.timezone.utc).isoformat(),"paths":paths,"results":{}}
for tag,route,extra in [("signed","/api/queue",{}),("public-own","/api/pending",{"by":"tharunekam"}),("public-other","/api/pending",{"by":"lefttosolve2"})]:
    params={"paths":",".join(paths),"view":"earliest",**extra}
    url="https://lefttosolve.com"+route+"?"+urllib.parse.urlencode(params)
    request=urllib.request.Request(url,headers={"Accept":"application/json","User-Agent":"open-math-agents-W382-priority-recheck/1"})
    with urllib.request.urlopen(request,timeout=35) as response:
        assert response.status==200
        raw=response.read()
    (out/(tag+".json")).write_bytes(raw)
    data=json.loads(raw)
    if tag=="signed":assert data["enabled"] is True and data["live"] is True
    summary["results"][tag]=data
(out/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
print("W382_REDUCTION_PRIORITY",json.dumps(summary),flush=True)
