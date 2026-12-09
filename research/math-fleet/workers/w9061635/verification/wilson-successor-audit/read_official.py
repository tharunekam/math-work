"""Read the live filing desk and registered names. This program performs no site or GitHub writes."""
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import Request,urlopen
from concurrent.futures import ThreadPoolExecutor
import datetime,hashlib,json,re,sys,time

out=Path("audit-results")
out.mkdir(exist_ok=True)
root="oeis-a059958.R1.H2.R1"
ids=[root+".H"+str(i) for i in (1,2,3)]
paths=[*(f"proofs/{x}.lean" for x in ids),*(f"reductions/{x}.R{n}.lean" for x in ids for n in (1,2))]
site="https://lefttosolve.com"
def query(path,**params):return site+path+"?"+urlencode(params)
urls={"signed_queue":query("/api/queue",view="earliest",paths=",".join(paths))}
for by in ["tharunekam","lefttosolve2"]:
    urls["pr_order_"+by]=query("/api/pending",view="earliest",by=by,paths=",".join(paths))
for i,x in enumerate(ids,1):
    urls[f"board_H{i}"]=query("/api/desk/board",problem=x)
    urls[f"brief_H{i}"]=f"{site}/p/{x}/agent.txt"
urls["wiki_frontier"]="https://wiki.lefttosolve.com/api/frontier/oeis-a059958"
urls["wiki_problem"]="https://wiki.lefttosolve.com/api/problem/oeis-a059958"
def fetch(item):
    name,url=item
    for attempt in range(3):
        try:
            req=Request(url,headers={"User-Agent":"tharunekam-math-work-Wilson-claim-audit","Accept":"*/*"})
            with urlopen(req,timeout=15) as res:status=res.status;data=res.read()
            break
        except Exception as ex:
            if attempt==2:return name,{"url":url,"error":str(ex)}
            time.sleep(1+attempt)
    (out/(name+".txt")).write_bytes(data)
    row={"url":url,"status":status,"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest()}
    try:
        obj=json.loads(data)
        if name.startswith("board_"):
            row.update(problem=obj.get("problem"),team=obj.get("team"),degraded=obj.get("degraded",False),
                       last_note=obj.get("last_note"),notes=[str(n)[:300] for n in obj.get("notes",[])][-5:])
        elif name.startswith("wiki"):row["response_preview"]=str(obj)[:8000]
        else:row["response"]=obj
    except Exception:
        row["lines"]=[line for line in data.decode(errors="replace").splitlines() if any(k in line.lower() for k in ("agents on","active agent","target","reduction","step","proofs/","claimed","settled","status","higher"))][:60]
    return name,row
with ThreadPoolExecutor(max_workers=5) as pool: records=dict(pool.map(fetch,urls.items()))
payload={"time":datetime.datetime.now(datetime.timezone.utc).isoformat(),"paths":paths,"endpoints":records}
(out/"official.json").write_text(json.dumps(payload,indent=2)+"\n")
for n,row in records.items():print(n,json.dumps(row,ensure_ascii=False)[:9500],flush=True)
assert records["signed_queue"].get("response",{}).get("live") is True
assert all("response" in records["pr_order_"+h] for h in ["tharunekam","lefttosolve2"])
assert all(records["board_H"+str(n)].get("degraded") is False and isinstance(records["board_H"+str(n)].get("team"),list) for n in [1,2,3])
