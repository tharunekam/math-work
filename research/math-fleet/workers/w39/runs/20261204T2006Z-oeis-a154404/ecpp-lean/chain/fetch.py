"""Download only authenticated GitHub Actions artifact ZIPs, verifying the server digest."""
import hashlib, json, os, re, shutil, stat, sys, tempfile, urllib.request, zipfile
from pathlib import Path, PurePosixPath

REPO="tharunekam/math-work"
FLOW=".github/workflows/w39-ecpp-chain.yml"
BRANCH="research/math-fleet/w39"
API="https://api.github.com/repos/"+REPO
class Redirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl):
        dest=super().redirect_request(req,fp,code,msg,headers,newurl)
        if dest is not None and urllib.parse.urlsplit(newurl).netloc!=urllib.parse.urlsplit(req.full_url).netloc:
            dest.remove_header("Authorization")
        return dest
def request(url):
    hdr={"Accept":"application/vnd.github+json","User-Agent":"W39-ECPP-archive","X-GitHub-Api-Version":"2022-11-28","Authorization":"Bearer "+os.environ["GITHUB_TOKEN"]}
    return urllib.request.build_opener(Redirect()).open(urllib.request.Request(url,headers=hdr),timeout=90)
def api(path):
    with request(API+path) as response: return json.load(response)
def transfer(artifact,dest,expected=None):
    if artifact.get("expired"): raise ValueError("expired artifact")
    digest=artifact["digest"]
    if not re.fullmatch(r"sha256:[0-9a-f]{64}",digest) or (expected and digest!=expected): raise ValueError("unexpected artifact digest")
    dest=Path(dest); dest.mkdir(parents=True,exist_ok=True)
    with tempfile.NamedTemporaryFile() as tmp:
        h=hashlib.sha256()
        with request(API+"/actions/artifacts/"+str(artifact["id"])+"/zip") as response:
            while chunk:=response.read(1024*1024): tmp.write(chunk); h.update(chunk)
        tmp.flush(); tmp.seek(0)
        if "sha256:"+h.hexdigest()!=digest: raise ValueError("GitHub archive bytes failed SHA-256")
        with zipfile.ZipFile(tmp) as z:
            seen=set()
            for f in z.infolist():
                p=PurePosixPath(f.filename)
                if str(p)!=f.filename.rstrip('/') or any(part in ('','.','..') for part in p.parts) or p.is_absolute() or ".." in p.parts or "\\" in f.filename or f.filename in seen or stat.S_ISLNK(f.external_attr>>16): raise ValueError("invalid ZIP path")
                seen.add(f.filename)
                if f.is_dir(): continue
                path=dest.joinpath(*p.parts); path.parent.mkdir(parents=True,exist_ok=True)
                with z.open(f) as src,path.open("wb") as output: shutil.copyfileobj(src,output)
    print("ARCHIVE",artifact["id"],artifact["name"],digest,flush=True)
def run_artifact(run,tag,dest,must=True,approved=None):
    run=int(run)
    if approved:
        info=api(f"/actions/runs/{run}")
        if (not re.fullmatch("[0-9a-f]{40}",approved) or info["head_sha"]!=approved or info["head_repository"]["full_name"]!=REPO or info["head_branch"]!=BRANCH or info["path"].split("@")[0]!=FLOW or info["status"]!="completed"):
            raise ValueError("untrusted resume run or head")
    elif run!=int(os.environ["GITHUB_RUN_ID"]): raise ValueError("unapproved foreign artifact")
    listed=api(f"/actions/runs/{run}/artifacts?per_page=100")
    if listed["total_count"]>100: raise ValueError("artifact count needs pagination")
    matches=[]
    pat=re.compile(r"w39-chain-"+re.escape(tag)+r"-a([0-9]+)$")
    for obj in listed["artifacts"]:
        m=pat.fullmatch(obj["name"])
        if m and not obj["expired"] and obj.get("workflow_run",{}).get("id",run)==run:
            matches.append((int(m[1]),obj["id"],obj))
    if not matches:
        if must: raise ValueError("missing archive "+tag+" for "+str(run))
        return False
    transfer(max(matches,key=lambda x:x[:2])[2],dest)
    return True
def main():
    mode=sys.argv[1]
    if mode=="endpoint":
        obj=api("/actions/artifacts/15906345209")
        if obj["workflow_run"]["id"]!=47456988317: raise ValueError("wrong endpoint run")
        transfer(obj,sys.argv[2],"sha256:21266eed5a2c6e9cec062d6f90e1c3dfa84b3b1a27d707da1d50674f931039d8")
    elif mode=="checkpoint":
        if int(os.environ.get("GITHUB_RUN_ATTEMPT","1"))>1:
            if run_artifact(os.environ["GITHUB_RUN_ID"],sys.argv[2],sys.argv[3],must=False): return
        run=os.environ.get("RESUME_RUN",""); commit=os.environ.get("RESUME_HEAD","")
        if run or commit:
            if not run or not commit: raise ValueError("both resume identifiers required")
            run_artifact(run,sys.argv[2],sys.argv[3],must=False,approved=commit)
    elif mode=="current": run_artifact(os.environ["GITHUB_RUN_ID"],sys.argv[2],sys.argv[3])
    elif mode=="resume":
        run=os.environ.get("RESUME_RUN",""); commit=os.environ.get("RESUME_HEAD","")
        if run or commit:
            if not run or not commit: raise ValueError("both resume identifiers required")
            run_artifact(run,sys.argv[2],sys.argv[3],must=False,approved=commit)
    else: raise ValueError("unknown artifact mode")
if __name__=="__main__": main()
