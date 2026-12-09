"""Audit live priority and, if available, independently validate the clean stock artifacts."""
from datetime import datetime, timezone
from hashlib import sha256
import json
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request
from zipfile import ZipFile

dest=Path("results").resolve()
dest.mkdir(exist_ok=True)
target="Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H2.R2.H2.R1.H2.R1.H2.R1.H4.R1.H1"
file="proofs/"+target+".lean"
fork="tharunekam/open-math-agents"
up="lefttosolve2/open-math-agents"
work="tharunekam/math-work"
base="74bc0e1825c0f81917213c6adfa07a2db85eb747"
head="8067e130b577cab7f56ec9353ae7bbc1c494ca1a"
trigger="a563116afaf9f3bf3cdb46f4b44c746296124bc0"
digest="67a25b8b8cdb1a58e261ab8830a944cd1188f9ee57fc542d3c50edd240e1cb9e"
blob="0a6ef7f0e9f1d6b0b8980b5492c2088e8809af1b"
ref="submit/erdos1052-forced8191-2333-b855"
run=48200305969
sha="bc027ccf851d75b50b3751779fee6099c66a99828719fffa8079b7703fbc946e"
start=69375
guard=Path("source").resolve()/"verification/erdos1052/prime41-8191/2333"
def save(name,obj):
    (dest/name).write_text(json.dumps(obj,indent=2)+"\n")
def download(url):
    req=urllib.request.Request(url,headers={"User-Agent":"math-work-2333-registered-verification","Accept":"application/json","Cache-Control":"no-cache"})
    with urllib.request.urlopen(req,timeout=40) as response:
        return response.read()
def service(path,**params):
    return json.loads(download("https://lefttosolve.com/api/"+path+"?"+urllib.parse.urlencode(params)))
class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl):
        redirected=super().redirect_request(req,fp,code,msg,headers,newurl)
        if redirected and urllib.parse.urlsplit(req.full_url).netloc != urllib.parse.urlsplit(newurl).netloc:
            redirected.remove_header("Authorization")
        return redirected
def api(path,raw=False):
    req=urllib.request.Request("https://api.github.com/"+path,headers={"User-Agent":"math-work-2333-clean-receipt","Accept":"application/vnd.github+json","Authorization":"Bearer "+os.environ["GH_TOKEN"]})
    with urllib.request.build_opener(SafeRedirect()).open(req,timeout=45) as response:
        result=response.read()
    return result if raw else json.loads(result)
def collision(path):
    if not path.endswith(".lean") or "/" not in path: return False
    folder,name=path.split("/",1)
    if folder not in ("proofs","reductions","disproofs"): return False
    name=name[:-5]
    return name==target or name.startswith(target+".") or (folder in ("proofs","disproofs") and target.startswith(name+"."))
def utc():
    return datetime.now(timezone.utc).isoformat()
def audit_priority():
    global sha
    end=service("receipts",limit=1)["head"]
    seq=start
    hits=[]
    while seq<end["seq"]:
        page=service("receipts",after=seq,limit=1000)["receipts"]
        assert len(page)>=min(1000,end["seq"]-seq)
        for row in page[:end["seq"]-seq]:
            seq+=1
            fields=row["line"].split(" ")
            assert row["seq"]==seq and fields[0]=="r1" and int(fields[1])==seq
            assert fields[-1]==sha and sha256(row["line"].encode()).hexdigest()==row["entryHash"]
            sha=row["entryHash"]
            if collision(fields[4]):hits.append({"seq":seq,"path":fields[4],"author":fields[3]})
    assert sha==end["hash"] and seq==end["seq"]
    queue=service("queue",paths=file,view="earliest")
    assert queue["live"] and queue["enabled"] and isinstance(queue["earliest"],dict)
    latest=api("repos/"+up+"/git/ref/heads/main")["object"]["sha"]
    old_paths=json.loads((guard/"independent-clean-audit.json").read_bytes())["fresh_stock_lint_and_comparison"]["paths"]
    def live_blob(item):
        path,old=item
        path_url="https://raw.githubusercontent.com/"+up+"/"+latest+"/"+path
        try:
            data=download(path_url)
        except urllib.error.HTTPError as err:
            if err.code!=404: raise
            now=None
        else:
            import hashlib
            now=hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
        return path,{"expected":old["clean"],"current":now}
    with ThreadPoolExecutor(max_workers=6) as pool:
        paths=dict(pool.map(live_blob,old_paths.items()))
    assert len(paths)==33
    one=api("repos/"+fork+"/commits/"+head)
    assert len(one["parents"])==len(one["files"])==1 and one["parents"][0]["sha"]==base
    assert one["files"][0]["filename"]==file and one["files"][0]["sha"]==blob
    duplicates=api("repos/"+up+"/pulls?state=all&head="+urllib.parse.quote("tharunekam:"+ref,safe=""))
    return {"checked_at":utc(),"main":latest,"fork_head":head,"start_seq":start,"head":end,"total_verified_rows":seq,
            "tracked_paths":len(paths),"changed_inputs":{p:r for p,r in paths.items() if r["expected"]!=r["current"]},"exact_descendant_or_new_ancestor_proof":hits,"queue":queue,"pulls_for_submission_branch":[x["html_url"] for x in duplicates]}
try:
    priority=audit_priority()
except Exception as exc:
    priority={"checked_at":utc(),"status":"source_unavailable","error":str(exc)}
save("signed-and-fork.json",priority)
print("PRIORITY",json.dumps(priority),flush=True)
meta=api(f"repos/{work}/actions/runs/{run}")
assert meta["head_sha"]==trigger
result={"checked_at":utc(),"run":run,"url":meta["html_url"],"attempt":meta["run_attempt"],"status":meta["status"],"conclusion":meta["conclusion"]}
save("clean-state.json",result)
print("CLEAN RUN",json.dumps(result),flush=True)
if meta["status"]!="completed": sys.exit(0)
assets=api(f"repos/{work}/actions/runs/{run}/artifacts?per_page=100")["artifacts"]
zips={}
for suffix,prefix in [("case","forced-8191-clean-verdict-"),("environment","forced-8191-environment-")]:
    expected=prefix+str(run)+"-"+str(meta["run_attempt"])
    art=next((a for a in assets if a["name"]==expected and not a["expired"]),None)
    if art is None:
        if meta["conclusion"]=="success":raise RuntimeError("Successful run is missing "+expected)
        continue
    path=dest/("clean-"+suffix+".zip")
    path.write_bytes(api(f"repos/{work}/actions/artifacts/{art['id']}/zip",raw=True))
    data=path.read_bytes()
    assert len(data)==art["size_in_bytes"]
    if art.get("digest"):
        assert "sha256:"+sha256(data).hexdigest()==art["digest"]
    zips[suffix]=path
if meta["conclusion"]!="success": sys.exit(0)
with ZipFile(zips["case"]) as archive:
    raw={Path(name).name:archive.read(name) for name in archive.namelist() if not name.endswith("/")}
binding=json.loads(raw["binding.json"])
assert binding["head"]==head and binding["base"]==base and binding["blob"]==blob and binding["target"]=="OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H2_R2_H2_R1_H2_R1_H2_R1_H4_R1.H1"
source=download("https://raw.githubusercontent.com/"+fork+"/"+head+"/"+file)
assert source==raw["submitted.lean"] and sha256(source).hexdigest()==digest and len(source)==59577
assert len(binding["ancestors"])==10 and json.loads(raw["parent-build.json"])["build_exit"]==0
workdir=Path("reader-work").resolve()
(workdir/"lane8191").mkdir(parents=True,exist_ok=True)
(workdir/"2333-8191-adapter").mkdir(exist_ok=True)
(workdir/"2333-8191-adapter/fixed-v2-candidate.lean").write_bytes(source)
shutil.copyfile(guard/"refined-lint.json",workdir/"lane8191/refined-lint.json")
os.chdir(workdir)
runpy.run_path(str(guard/"read_verdict.py"))["read_receipt"]("clean",zips["case"],zips["environment"],trigger,dest/"clean-accepted.json")
summary=json.loads((dest/"clean-accepted.json").read_bytes())
assert summary["status"]=="accepted" and summary["exit"]==0 and summary["binding"]["head"]==head
print("VERIFIED CLEAN ACCEPTANCE",head,summary["git_blob"],flush=True)
