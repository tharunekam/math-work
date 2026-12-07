"""Save byte-exact runner results on the existing W101 branch."""
import base64
import datetime
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

BRANCH = "research/math-fleet/w101"
REPO = "tharunekam/math-work"
D = "research/math-fleet/workers/w101/packing/n52-two-additions-resume-20261206"
W854 = "research/math-fleet/workers/w854/publication/accepted-slope-pair/original"
R = "research/math-fleet/workers/w101/publication/reconciliation"
PATHS = ["reductions/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.lean","proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H1.lean","reductions/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H2.R1.lean","proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H2.R1.H2.lean","proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H2.R1.H1.lean","proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H4.R1.H3.R1.H1.lean"]

def api(path, method="GET", body=None):
    req = urllib.request.Request("https://api.github.com/repos/" + REPO + "/" + path,
        data=None if body is None else json.dumps(body).encode(), method=method,
        headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"], "Accept":"application/vnd.github+json",
                 "Content-Type":"application/json", "User-Agent":"w101-native-receipt"})
    with urllib.request.urlopen(req, timeout=30) as response:
        return json.load(response)

def git_hash(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()

def contents(path, ref):
    try:
        return api("contents/"+path+"?"+urllib.parse.urlencode({"ref":ref}))
    except urllib.error.HTTPError as error:
        if error.code == 404:
            return None
        raise

def publish(files, message):
    objects = {}
    for path, data in files.items():
        blob = api("git/blobs", "POST", {"content":base64.b64encode(data).decode(), "encoding":"base64"})
        assert blob["sha"] == git_hash(data)
        objects[path] = blob["sha"]
    for attempt in range(6):
        base = api("git/ref/heads/"+BRANCH)["object"]["sha"]
        new = []
        for path, sha in objects.items():
            present = contents(path, base)
            if present:
                assert present["sha"] == sha, ("conflicting durable record",path)
            else:
                new.append({"path":path,"mode":"100644","type":"blob","sha":sha})
        if not new:
            print("Originals already preserved at", base, flush=True)
            return
        root = api("git/commits/"+base)["tree"]["sha"]
        tree = api("git/trees","POST",{"base_tree":root,"tree":new})
        head = api("git/commits","POST",{"message":message,"tree":tree["sha"],"parents":[base]})["sha"]
        diff = api("compare/"+base+"..."+head)["files"]
        assert {f["filename"]:f["sha"] for f in diff if f["status"]=="added"} == {e["path"]:e["sha"] for e in new}
        assert len(diff)==len(new)
        try:
            api("git/refs/heads/"+BRANCH,"PATCH",{"sha":head,"force":False})
        except urllib.error.HTTPError as error:
            if error.code in (409,422) and api("git/ref/heads/"+BRANCH)["object"]["sha"]!=base:
                time.sleep(1+attempt)
                continue
            raise
        for path,sha in objects.items():
            assert contents(path,head)["sha"]==sha
        print("Verified worker commit",head,objects,flush=True)
        return
    raise RuntimeError("Concurrent worker updates")

def optional_transfer():
    original = R+"/w854-stock-16051814299.zip"
    if api("pulls/436")["merged"] or contents(original,BRANCH):
        print("The original W854 intake/transfer is already recorded.")
        return
    older = contents(W854,"research/math-fleet/w854") or []
    members = {a+b for a in ("split","slope18","slope19") for b in (".verdict.json",".exit")}
    members.update(("sources.sha256","clean.commit","clean-commit.txt"))
    if members <= {e["name"] for e in older}:
        print("The original raw W854 members already exist on the owning branch.")
        return
    # curl strips the Authorization header when following a cross-host redirect.
    url = "https://api.github.com/repos/"+REPO+"/actions/artifacts/16051814299/zip"
    data = subprocess.check_output(["curl","--fail","--silent","--show-error","--location",
        "--max-time","60","--proto","=https","--proto-redir","=https","-H","Authorization: Bearer "+os.environ["GH_TOKEN"],url])
    assert len(data)==15443 and hashlib.sha256(data).hexdigest()=="8b0f8cac8dda9fad763ad4cfb55ef2aa08f5de779ecf686d5521e0ce1d0c216e"
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        assert members <= set(z.namelist())
        for name in ("split","slope18","slope19"):
            assert z.read(name+".exit").strip()==b"0"
            assert isinstance(json.loads(z.read(name+".verdict.json")),dict)
        assert z.read("sources.sha256").strip() and z.read("clean-commit.txt").strip() and z.read("clean.commit").strip()
    publish({original:data},"oeis-a247824: preserve original three accepted W854 verdicts and sources (0 sorry)")
    with open(os.environ["GITHUB_STEP_SUMMARY"],"a") as summary:
        print("Transferred byte-exact original W854 receipt ZIP, SHA256 8b0f8cac8dda9fad763ad4cfb55ef2aa08f5de779ecf686d5521e0ce1d0c216e.",file=summary)

def read_priority():
    queries = [("queue",{}),("pending",{"handle":"tharunekam"}),("pending",{"handle":"julianibarz"})]
    results = []
    for route,query in queries:
        q=dict(view="earliest",paths=",".join(PATHS),**query)
        url="https://www.lefttosolve.com/api/"+route+"?"+urllib.parse.urlencode(q)
        req=urllib.request.Request(url,headers={"Accept":"application/json","User-Agent":"math-fleet-priority-read"})
        with urllib.request.urlopen(req,timeout=15) as response:
            raw=response.read(2_000_001)
            assert len(raw)<2_000_001
            json.loads(raw)
            results.append({"url":url,"status":response.status,"utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"raw_response":raw.decode()})
    target=Path(os.environ["RUNNER_TEMP"])/"n52-results"
    target.mkdir(exist_ok=True)
    (target/"six-path-priority-read.json").write_text(json.dumps({"paths":PATHS,"queries":results},indent=2)+"\n")
    print(json.dumps(results),flush=True)

if __name__=="__main__":
    import sys
    if sys.argv[1]=="transfer":
        optional_transfer()
    elif sys.argv[1]=="priority":
        read_priority()
    elif sys.argv[1]=="native":
        out=Path(os.environ["RUNNER_TEMP"])/"n52-results"
        receipt="domains-2766-2797-verified.json"
        report=json.loads((out/receipt).read_text())
        archive=report["archive"]
        data=(out/archive).read_bytes()
        assert git_hash(data)==report["git_blob_sha1"] and hashlib.sha256(data).hexdigest()==report["sha256"]
        files={D+"/original-archives/"+archive:data,D+"/"+receipt:(out/receipt).read_bytes()}
        public=out/"six-path-priority-read.json"
        if public.exists():
            files[R+"/a247824-six-path-priority-"+os.environ["GITHUB_RUN_ID"]+".json"]=public.read_bytes()
        publish(files,"mo-314229: check N52 domains 2766–2797 and preserve original native archive (0 sorry in runner)")
    else:
        raise ValueError(sys.argv[1])
