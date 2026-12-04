"""Read-only host for the unchanged original exact-target planner."""
import base64, datetime as dt, hashlib, json, os, pathlib, subprocess, tempfile, urllib.request
REPO = "tharunekam/math-work"
API = "https://api.github.com/repos/" + REPO
SOURCE_BLOB = "64238cfd456f6017c3e78dbf0747b44ac0cb435d"
PREFIX = "research/math-fleet/workers/w10/hosted-original-claims"
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise RuntimeError("Redirect rejected")
opener = urllib.request.build_opener(NoRedirect())
def api(path):
    request = urllib.request.Request(API + path, headers={
        "Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
        "Accept": "application/vnd.github+json",
        "User-Agent": "w10-original-claims-read-only"})
    with opener.open(request, timeout=30) as response:
        raw = response.read(2_000_001)
    if len(raw)>2_000_000: raise ValueError("Oversized response")
    return json.loads(raw)
def blob(raw):
    return hashlib.sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()
def file(path, ref):
    item=api("/contents/"+path+"?ref="+ref)
    if item["type"]!="file" or item["encoding"]!="base64":
        raise ValueError("Expected regular source file")
    raw=base64.b64decode(item["content"])
    if blob(raw)!=item["sha"]: raise ValueError("File Git hash mismatch")
    return raw,item["sha"]
def snapshot(branch,path):
    head=api("/git/ref/heads/"+branch)["object"]["sha"]
    raw,sha=file(path,head)
    return head,raw,sha
event=os.environ["GITHUB_SHA"]
source,source_blob=file(PREFIX+"/agent_claims.py",event)
if source_blob!=SOURCE_BLOB: raise ValueError("Original planner source mismatch")
request_raw,request_blob=file(PREFIX+"/request.json",event)
request=json.loads(request_raw)
if set(request)!={"schema_version","action","request_id"} or request["schema_version"]!=1:
    raise ValueError("Invalid request")
action=request["action"]
if action.get("op")!="heartbeat" or "now" in action or action.get("track")!="lefttosolve":
    raise ValueError("Only a fresh read-only Left to Solve heartbeat proposal is allowed")
allowed={
 ("mo-511399","interactive-w10-20261202-mo518349-review",4),
 ("Erdos126.erdos_126.variants.isLittleO","interactive-w10-erdos126-smooth-pairs-20261204",3)}
if (action.get("task"),action.get("run_id"),action.get("generation")) not in allowed:
    raise ValueError("This bounded host is restricted to the two observed W10 leases")
mh,mraw,mb=snapshot("agent-operations","research/agent-operations/CONTROL.json")
lh,lraw,lb=snapshot("math-fleet-control","research/math-fleet/CONTROL.json")
action={**action,"now":dt.datetime.now(dt.UTC).isoformat().replace("+00:00","Z")}
with tempfile.TemporaryDirectory() as temporary:
    root=pathlib.Path(temporary)
    for name,raw in [("agent_claims.py",source),("modern.json",mraw),("legacy.json",lraw),("action.json",json.dumps(action).encode())]:
        (root/name).write_bytes(raw)
    command=["python3","agent_claims.py","--state","modern.json","--action","action.json",
             "--head",mh,"--blob",mb,"--legacy-state","legacy.json","--legacy-head",lh,"--legacy-blob",lb]
    completed=subprocess.run(command,cwd=root,env={"PATH":os.defpath,"PYTHONDONTWRITEBYTECODE":"1"},
                             text=True,capture_output=True,timeout=30,check=True)
    proposal=json.loads(completed.stdout)
receipt={"schema_version":1,"event_commit":event,"request_blob":request_blob,
         "source_git_blob":source_blob,"source_sha256":hashlib.sha256(source).hexdigest(),
         "snapshots":{"modern":{"head":mh,"blob":mb,"sha256":hashlib.sha256(mraw).hexdigest()},
                      "legacy":{"head":lh,"blob":lb,"sha256":hashlib.sha256(lraw).hexdigest()}},
         "action":action,"proposal":proposal,"remote_write_performed":False}
raw=json.dumps(receipt,ensure_ascii=False,separators=(",",":")).encode()
encoded=base64.b64encode(raw).decode()
chunks=[encoded[i:i+6000] for i in range(0,len(encoded),6000)]
print("W10_ORIGINAL_CLAIMS_META "+json.dumps({"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"chunks":len(chunks)}))
for i,chunk in enumerate(chunks): print(f"W10_ORIGINAL_CLAIMS_CHUNK {i+1}/{len(chunks)} {chunk}")
