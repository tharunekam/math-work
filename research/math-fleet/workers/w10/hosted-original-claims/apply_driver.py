"""Bounded original-planner heartbeat application for two already-owned W10 tasks."""
import base64, datetime as dt, hashlib, json, os, pathlib, subprocess, tempfile, urllib.request, urllib.error
REPO="tharunekam/math-work"
API="https://api.github.com/repos/"+REPO
PREFIX="research/math-fleet/workers/w10/hosted-original-claims"
SOURCE_BLOB="64238cfd456f6017c3e78dbf0747b44ac0cb435d"
CONTROL="research/agent-operations/CONTROL.json"
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): raise RuntimeError("Redirect rejected")
opener=urllib.request.build_opener(NoRedirect())
def api(path,data=None,method=None):
    raw=None if data is None else json.dumps(data).encode()
    req=urllib.request.Request(API+path,data=raw,method=method,headers={
        "Authorization":"Bearer "+os.environ["GITHUB_TOKEN"],"Accept":"application/vnd.github+json",
        "Content-Type":"application/json","User-Agent":"w10-guarded-existing-lease-renewal"})
    with opener.open(req,timeout=30) as response: result=response.read(2_000_001)
    if len(result)>2_000_000: raise ValueError("Oversized response")
    return json.loads(result)
def blob(raw): return hashlib.sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()
def file(path,ref):
    item=api("/contents/"+path+"?ref="+ref)
    if item["type"]!="file" or item["encoding"]!="base64": raise ValueError("Expected source file")
    raw=base64.b64decode(item["content"])
    if blob(raw)!=item["sha"]: raise ValueError("Git blob mismatch")
    return raw,item["sha"]
def snapshot(branch,path):
    head=api("/git/ref/heads/"+branch)["object"]["sha"]
    raw,sha=file(path,head)
    return head,raw,sha
def frame(receipt):
    raw=json.dumps(receipt,ensure_ascii=False,separators=(",",":")).encode()
    encoded=base64.b64encode(raw).decode()
    pieces=[encoded[i:i+6000] for i in range(0,len(encoded),6000)]
    print("W10_RENEWAL_META "+json.dumps({"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"chunks":len(pieces)}))
    for i,piece in enumerate(pieces): print(f"W10_RENEWAL_CHUNK {i+1}/{len(pieces)} {piece}")
event=os.environ["GITHUB_SHA"]
source,source_blob=file(PREFIX+"/agent_claims.py",event)
if source_blob!=SOURCE_BLOB: raise ValueError("Original planner changed")
request_raw,request_blob=file(PREFIX+"/renewal-request.json",event)
request=json.loads(request_raw)
if set(request)!={"schema_version","request_id","actions"} or request["schema_version"]!=1:
    raise ValueError("Request schema")
if not 1<=len(request["actions"])<=2: raise ValueError("Bounded action count")
allowed={
 ("mo-511399","interactive-w10-20261202-mo518349-review",4),
 ("Erdos126.erdos_126.variants.isLittleO","interactive-w10-erdos126-smooth-pairs-20261204",3)}
for a in request["actions"]:
    if a.get("op") not in {"heartbeat","release"} or a.get("track")!="lefttosolve" or "now" in a: raise ValueError("Existing-lease heartbeat or release only")
    if (a.get("task"),a.get("run_id"),a.get("generation")) not in allowed: raise ValueError("Owner/generation restriction")
if len({a["task"] for a in request["actions"]})!=len(request["actions"]): raise ValueError("Duplicate action")
results=[]
for requested in request["actions"]:
    for attempt in range(6):
        mh,mraw,mb=snapshot("agent-operations",CONTROL)
        lh,lraw,lb=snapshot("math-fleet-control","research/math-fleet/CONTROL.json")
        action={**requested,"now":dt.datetime.now(dt.UTC).isoformat().replace("+00:00","Z")}
        with tempfile.TemporaryDirectory() as tmp:
            root=pathlib.Path(tmp)
            for name,raw in [("agent_claims.py",source),("modern.json",mraw),("legacy.json",lraw),("action.json",json.dumps(action).encode())]:
                (root/name).write_bytes(raw)
            command=["python3","agent_claims.py","--state","modern.json","--action","action.json",
                     "--head",mh,"--blob",mb,"--legacy-state","legacy.json","--legacy-head",lh,"--legacy-blob",lb]
            checked=subprocess.run(command,cwd=root,env={"PATH":os.defpath,"PYTHONDONTWRITEBYTECODE":"1"},
                                   text=True,capture_output=True,timeout=30,check=True)
            proposal=json.loads(checked.stdout)
        if not proposal["changed"] or proposal["status"]!=action["op"]: raise ValueError("No eligible lease action")
        before=json.loads(mraw); after=json.loads(proposal["content"]); key="lefttosolve:"+action["task"]
        expected=json.loads(mraw);expected["revision"]+=1
        expected["tasks"][key]["expires_at"]=proposal["expires_at"]
        if "checkpoint" in action: expected["tasks"][key]["checkpoint"]=action["checkpoint"]
        if expected!=after: raise ValueError("Unrelated registry modification")
        if (proposal["run_id"],proposal["generation"])!=(action["run_id"],action["generation"]):
            raise ValueError("Planner owner mismatch")
        parent=api("/git/commits/"+mh)
        created_blob=api("/git/blobs",{"content":proposal["content"],"encoding":"utf-8"},"POST")
        if created_blob["sha"]!=proposal["new_blob"]: raise ValueError("Proposed blob differs")
        tree=api("/git/trees",{"base_tree":parent["tree"]["sha"],"tree":[{"path":CONTROL,"mode":"100644","type":"blob","sha":created_blob["sha"]}]},"POST")
        commit=api("/git/commits",{"message":"W10 "+action["op"]+" "+action["task"]+" via unchanged original planner","tree":tree["sha"],"parents":[mh]},"POST")
        if api("/git/ref/heads/math-fleet-control")["object"]["sha"]!=lh: continue
        if api("/git/ref/heads/agent-operations")["object"]["sha"]!=mh: continue
        age=(dt.datetime.now(dt.UTC)-dt.datetime.fromisoformat(action["now"].replace("Z","+00:00"))).total_seconds()
        if age>60: continue
        try:
            api("/git/refs/heads/agent-operations",{"sha":commit["sha"],"force":False},"PATCH")
        except urllib.error.HTTPError as error:
            if error.code not in {409,422,502,503,504}: raise
            bh,braw,bb=snapshot("agent-operations",CONTROL)
            if json.loads(braw)["tasks"][key]!=after["tasks"][key]: continue
        committed_raw,committed_blob=file(CONTROL,commit["sha"])
        if json.loads(committed_raw)!=after or committed_blob!=proposal["new_blob"]:
            raise ValueError("Immutable committed registry differs")
        bh,braw,bb=snapshot("agent-operations",CONTROL)
        live_matches=json.loads(braw)["tasks"][key]==after["tasks"][key]
        results.append({"action":action,"proposal":proposal,"source_snapshot":{"head":mh,"blob":mb,"sha256":hashlib.sha256(mraw).hexdigest()},
                        "legacy_snapshot":{"head":lh,"blob":lb,"sha256":hashlib.sha256(lraw).hexdigest()},
                        "commit":commit["sha"],"readback_head":bh,"readback_blob":bb,"record":after["tasks"][key],"attempt":attempt+1,"immutable_commit_verified":True,"live_readback_matches":live_matches})
        break
    else: raise RuntimeError("Repeated registry contention; no force update attempted")
frame({"schema_version":1,"event_commit":event,"request_blob":request_blob,"source_git_blob":source_blob,
       "source_sha256":hashlib.sha256(source).hexdigest(),"results":results,"scope":"Only the requested existing W10 heartbeat/release actions; force=false"})
