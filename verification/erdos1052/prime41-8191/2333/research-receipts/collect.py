"""Copy the original research artifacts verbatim and expose the failed native diagnostics."""
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import sys
import time
import urllib.parse
import urllib.request
from zipfile import ZipFile

root=Path(__file__).resolve().parent
out=root/"archives"
out.mkdir(exist_ok=True)
run=48204917674
repo="tharunekam/math-work"
class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,url):
        dst=super().redirect_request(req,fp,code,msg,headers,url)
        if dst and urllib.parse.urlsplit(req.full_url).netloc != urllib.parse.urlsplit(url).netloc:
            dst.remove_header("Authorization")
        return dst
def api(path,raw=False):
    req=urllib.request.Request("https://api.github.com/repos/"+repo+"/"+path,headers={"User-Agent":"registered-math-research-receipts","Accept":"application/vnd.github+json","Authorization":"Bearer "+os.environ["GH_TOKEN"]})
    with urllib.request.build_opener(SafeRedirect()).open(req,timeout=50) as r:
        data=r.read()
    return data if raw else json.loads(data)
def save(name,obj):
    (out/name).write_text(json.dumps(obj,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
for observation in range(30):
    a=api(f"actions/runs/{run}")
    assert a["head_sha"]=="5550f504d3ec76913876ef22f98baa85516fcf3d"
    if a["status"]=="completed":break
    if observation!=29:time.sleep(30)
rs=api(f"actions/runs/{run}/artifacts?per_page=100")["artifacts"]
results={}
for lane in ("h1","h2","summary"):
    prefix="repeated41-research-summary-" if lane=="summary" else "repeated41-"+lane+"-research-"
    art=next((q for q in rs if q["name"]==prefix+str(run)+"-"+str(a["run_attempt"]) and not q["expired"]),None)
    if not art:continue
    data=api("actions/artifacts/"+str(art["id"])+"/zip",raw=True)
    hashval=sha256(data).hexdigest()
    assert len(data)==art["size_in_bytes"] and art.get("digest") in (None,"sha256:"+hashval)
    (out/(lane+".zip")).write_bytes(data)
    rec={"id":art["id"],"size":len(data),"sha256":hashval,"name":art["name"]}
    results[lane]=rec
    with ZipFile(io.BytesIO(data)) as archive:
        assert archive.testzip() is None
        entries={k:archive.read(k) for k in archive.namelist() if not k.endswith("/")}
        jd={}
        for k,raw in entries.items():
            name=Path(k).name
            if name in ("verdict.json","summary.json") or name.endswith(".verdict.json"):
                jd[k]=json.loads(raw)
        rec["verdicts"]=jd
        rec["diagnostics"]={}
        for k,raw in entries.items():
            if not k.endswith((".stdout",".stderr")):continue
            txt=raw.decode("utf-8",errors="replace")
            low=txt.lower()
            if txt.strip() and (any(s in low for s in ("error:", "warning:", "failed", "unknown ", "unsolved goal", "unexpected", "not found", "mismatch", "unknown constant", "sorryax")) or "axiom-audit" in k):
                rec["diagnostics"][k]=txt[:18000]
    print("ARCHIVE",lane,art["id"],hashval,flush=True)
    print(json.dumps(rec["verdicts"],ensure_ascii=False)[:20000],flush=True)
    for k,v in rec["diagnostics"].items():print(k,v[:4000],flush=True)
save("raw-receipts.json",{"run":run,"trigger":a["head_sha"],"status":a["status"],"conclusion":a["conclusion"],"artifacts":results})
assert "h1" in results
if a["status"]=="completed":assert {"h1","h2","summary"}==set(results)
