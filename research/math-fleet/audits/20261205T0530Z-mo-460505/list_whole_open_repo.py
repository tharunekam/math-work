"""Read every core REST pull-request list page, pin public head/base SHAs, and record server rate-limit controls."""
import base64, datetime as dt, gzip, hashlib, json, os, pathlib, re, time, urllib.error, urllib.parse, urllib.request
def iso():return dt.datetime.now(dt.timezone.utc).isoformat()
def h(b):return hashlib.sha256(b).hexdigest()
BASE="https://api.github.com/repos/lefttosolve2/open-math-agents/pulls"
start=time.time();budget=99*60
out={"run":os.environ["GITHUB_RUN_ID"],"started":iso(),"endpoint":BASE,"sort":"created","direction":"asc","per_page":100,"pages":[],"rate_events":[],"gaps":[],"rows":{}}
def read(url):
    while True:
        try:
            req=urllib.request.Request(url,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"User-Agent":"mo-460505-public-source-census","Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28"})
            with urllib.request.urlopen(req,timeout=75) as r:return r.read(),r.headers
        except urllib.error.HTTPError as e:
            body=e.read();retry=e.headers.get("Retry-After");reset=e.headers.get("X-RateLimit-Reset");rem=e.headers.get("X-RateLimit-Remaining")
            if e.code in (403,429) and (retry or rem=="0" or b"rate limit" in body.lower()):
                wait=int(retry) if retry and retry.isdigit() else max(0,int(reset)-int(time.time())+3) if reset and rem=="0" else 65
                out["rate_events"].append({"at":iso(),"status":e.code,"resource":e.headers.get("X-RateLimit-Resource"),"remaining":rem,"retry_after":retry,"reset":reset,"wait_seconds":wait})
                if time.time()+wait-start>budget:raise RuntimeError("core rate window extends past this bounded collection")
                time.sleep(max(2,wait));continue
            raise RuntimeError("core API "+str(e.code)+": "+body.decode(errors="replace")[:230])
def nexturl(headers):
    m=re.search(r'<([^>]+)>; rel="next"',headers.get("Link",""));return m[1] if m else None
def record(item):
    head=item["head"]["sha"];base=item["base"]["sha"];n=item["number"]
    assert re.fullmatch("[a-f0-9]{40}",head) and re.fullmatch("[a-f0-9]{40}",base)
    old=out["rows"].get(str(n));out["rows"][str(n)]=[head,base,item["head"]["repo"]["full_name"] if item["head"].get("repo") else None,item["created_at"]]
    if old and old[0]!=head:out.setdefault("prior_heads",{}).setdefault(str(n),[]).append(old[0])
def query(params):return BASE+"?"+urllib.parse.urlencode(params)
here=query({"state":"open","per_page":100,"sort":"created","direction":"asc","page":1})
try:
    while here:
        b,hed=read(here);rows=json.loads(b);assert isinstance(rows,list)
        for v in rows:record(v)
        page={"page":len(out["pages"])+1,"url":here,"body_sha256":h(b),"rows":len(rows),"first":rows[0]["number"] if rows else None,"last":rows[-1]["number"] if rows else None,"server_date":hed.get("Date"),"remaining":hed.get("X-RateLimit-Remaining"),"reset":hed.get("X-RateLimit-Reset"),"link":hed.get("Link")}
        out["pages"].append(page);here=nexturl(hed)
        if time.time()-start>budget:raise RuntimeError("bounded whole-open traversal expired")
    out["page_traversal_complete"]=True
    since=dt.datetime.fromtimestamp(start-10,dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    u=query({"state":"all","per_page":100,"sort":"updated","direction":"desc","page":1})
    out["changed_during_read"]={"since":since,"pages":[],"open_rechecked":0,"closed_observed":[]}
    while u:
        b,headers=read(u);rs=json.loads(b);recent=[v for v in rs if v["updated_at"]>=since]
        for v in recent:
            if v["state"]=="open":record(v);out["changed_during_read"]["open_rechecked"]+=1
            else:out["changed_during_read"]["closed_observed"].append(v["number"])
        out["changed_during_read"]["pages"].append({"url":u,"body_sha256":h(b),"recent_rows":len(recent)})
        if len(recent)<100:break
        u=nexturl(headers)
except Exception as e:out["gaps"].append(str(e))
out["finished"]=iso();out["count"]=len(out["rows"])
raw=(json.dumps(out,ensure_ascii=True,separators=(",",":"))+"\n").encode();pathlib.Path("all-open-core-roster.json").write_bytes(raw)
summary={k:v for k,v in out.items() if k not in ["rows","pages"]};summary["pages"]=len(out["pages"]);summary["roster_sha256"]=h(raw);summary["first_page"]=out["pages"][0] if out["pages"] else None;summary["last_page"]=out["pages"][-1] if out["pages"] else None
pathlib.Path("all-open-core-summary.json").write_text(json.dumps(summary,indent=2)+"\n")
print("CORE_LIST_RESULT",summary["pages"],out["count"],summary["roster_sha256"],out["gaps"])
