"""Read the official public signed receipt and scoped queue for the nine files, without updating either."""
import base64, concurrent.futures as cf, datetime as dt, gzip, hashlib, json, os, pathlib, urllib.error, urllib.parse, urllib.request
entry=json.loads(pathlib.Path(os.environ["INPUT"]).read_bytes())
targets={x["source"] for x in entry["records"]}
numbers={x["sequence"] for x in entry["records"]}
digests={x["submitted_source_sha256"] for x in entry["records"]}
def safe(obj):
    if isinstance(obj,(int,float,bool)) or obj is None:return obj
    if isinstance(obj,str):return obj if len(obj)<=1400 else {"length":len(obj),"sha256":hashlib.sha256(obj.encode()).hexdigest()}
    if isinstance(obj,list):return [safe(a) for a in obj[:500]] if len(obj)<=500 else {"items":len(obj)}
    if isinstance(obj,dict):return {k:safe(v) for k,v in obj.items() if k.lower() not in ("content","bytesbase64","base64","lean","signature")}
    return str(obj)
def selected(obj,path=""):
    hits=[]
    if isinstance(obj,dict):
        if any(isinstance(v,str) and (v in targets or v in digests) or isinstance(v,int) and v in numbers for v in obj.values()):hits.append([path,safe(obj)])
        for k,v in obj.items():
            if k in targets:hits.append([path+"."+k,safe(v)])
            if isinstance(v,(dict,list)):hits.extend(selected(v,path+"."+k))
    if isinstance(obj,list):
        for i,v in enumerate(obj):
            if isinstance(v,(dict,list)):hits.extend(selected(v,path+"["+str(i)+"]"))
    return hits
def get(arg):
    tag,url=arg;report={"tag":tag,"url":url}
    try:
        header={"Accept":"application/json","User-Agent":"math-fleet-existing-PR-receipt-audit/1"}
        with urllib.request.urlopen(urllib.request.Request(url,headers=header),timeout=35) as resp:
            data=resp.read(16000000);report.update(http_status=resp.status,bytes=len(data),content_type=resp.headers.get("Content-Type"),date=resp.headers.get("Date"),sha256=hashlib.sha256(data).hexdigest())
        obj=json.loads(data)
        if isinstance(obj,dict):
            report["top_level_keys"]=list(obj)
            report["summary"]={k:safe(v) for k,v in obj.items() if not isinstance(v,(dict,list)) and k.lower() not in ("signature","privatekey","publickey")}
            report["collection_sizes"]={k:len(v) for k,v in obj.items() if isinstance(v,(dict,list))}
        if tag in ("pending","queue"):report["reply"]=safe(obj)
        else:report["matching_records"]=selected(obj)
    except Exception as ex:report["error"]=str(ex)
    return report
root="https://www.lefttosolve.com"
params=urllib.parse.urlencode({"view":"earliest","paths":",".join(sorted(targets)),"by":"tharunekam"})
requests=[("submission",root+"/api/submissions/"+entry["original_signed_submission"]),("pending",root+"/api/pending?"+params),("queue",root+"/api/queue")]
with cf.ThreadPoolExecutor(max_workers=3) as pool:out=list(pool.map(get,requests))
record={"observed":dt.datetime.now(dt.timezone.utc).isoformat(),"run":os.environ["GITHUB_RUN_ID"],"responses":out}
raw=(json.dumps(record,ensure_ascii=True,indent=2)+"\n").encode()
pathlib.Path("public-signed-receipt-queue.json").write_bytes(raw)
payload=base64.b64encode(gzip.compress(raw,mtime=0)).decode()
print("W40_SITE_SHA",hashlib.sha256(raw).hexdigest())
for i in range(0,len(payload),6000):print("W40_SITE_CHUNK",i//6000,payload[i:i+6000])