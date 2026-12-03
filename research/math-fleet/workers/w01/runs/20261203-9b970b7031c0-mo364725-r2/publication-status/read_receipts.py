from pathlib import Path
from urllib.request import Request,urlopen
from urllib.error import HTTPError,URLError
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime,timezone
import json
ids=["21e04e08a8d3d2a5e5877161","2d5aa66fd9d57d79fc058b5e","c11f2080eb2749b07f8990b2"]
def read(sid):
    url="https://lefttosolve.com/api/submissions/"+sid
    row={"url":url,"method":"GET","attempts":1,"observed_at":datetime.now(timezone.utc).isoformat()}
    try:
        try:r=urlopen(Request(url,headers={"User-Agent":"w01-scout","Accept":"application/json"}),timeout=25)
        except HTTPError as e:r=e
        with r:
            row["http"]=r.status;row["server_date"]=r.headers.get("date")
            if r.status==200:row["response"]=json.load(r)
            else:row["outcome"]="unavailable"
    except (URLError,OSError,ValueError,TypeError):
        row["outcome"]="response_unavailable"
    return row
with ThreadPoolExecutor(max_workers=3) as pool:rows=list(pool.map(read,ids))
stamp=datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
p=Path("work/mo364725/publication-status");p.mkdir(exist_ok=True)
target=p/(stamp+".json");target.write_text(json.dumps(rows,indent=2)+"\n")
print(json.dumps({"path":str(target),"observations":[{"url":r["url"],"http":r.get("http"),"server_date":r.get("server_date"),"receipts":[{k:q.get(k) for k in ["seq","path","state","landed","reason","gitBlob","sha256"]} for q in r.get("response",{}).get("receipts",[])]} for r in rows]}))

