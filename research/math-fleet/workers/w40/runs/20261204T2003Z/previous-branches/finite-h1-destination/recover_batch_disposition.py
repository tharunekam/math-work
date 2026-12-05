"""Read the trusted live merger state, latest census, and verbatim older filed Git patch."""
import base64, hashlib, io, json, os, pathlib, re, subprocess, gzip, zipfile, concurrent.futures as cf
UP="lefttosolve2/open-math-agents";W="tharunekam/math-work"
prs=json.loads(pathlib.Path(os.environ["INPUT"]).read_bytes())["prs"]
def call(a,t=90):return subprocess.run(a,capture_output=True,timeout=t)
def gh(repo,path):
    for i in range(3):
        r=call(["gh","api","repos/"+repo+"/"+path],55)
        if r.returncode==0:return r.stdout
    raise RuntimeError("authorized API unavailable")
def sha(x):return hashlib.sha256(x).hexdigest()
rep={"run":os.environ["GITHUB_RUN_ID"],"gaps":[]}
try:
    doc=gh(W,"actions/artifacts/15915494982/zip");assert sha(doc)=="680cd2e6cfc00f00a6a06fceecf6d098f3bef1e57586520adbf307bf96568b24"
    with zipfile.ZipFile(io.BytesIO(doc)) as z:
        pat=z.read(next(p for p in z.namelist() if p.endswith("183529.patch")))
    assert sha(pat)=="75f0c42460f20920d85212f31418f5462c890019e97e8241d16da4bd6495efd5"
    rep["complete_patch_sha256"]=sha(pat);rep["complete_patch_base64"]=base64.b64encode(pat).decode()
except Exception as e:rep["gaps"].append(["patch",str(e)])
try:
    rt=pathlib.Path("state");rt.mkdir();call(["git","-C",str(rt),"init","--bare","-q"])
    def git(a):
        p=call(["git","-C",str(rt)]+a)
        if p.returncode:raise RuntimeError("git read "+p.stderr.decode(errors="replace")[-120:])
        return p.stdout
    origin="https://github.com/"+UP+".git"
    v=git(["ls-remote",origin,"refs/heads/merger-state"]).decode().split()[0];assert re.fullmatch(r"[a-f0-9]{40}",v)
    git(["fetch","--quiet","--no-tags","--depth=1",origin,"refs/heads/merger-state"])
    h=git(["rev-parse","FETCH_HEAD"]).decode().strip()
    assert re.fullmatch(r"[a-f0-9]{40}",h)
    rep["merger"]={"git_commit":h,"observed_ref_before_fetch":v,"files":{}}
    for fn in ("queue.tsv","done.list"):
        raw=git(["show",h+":"+fn]);lines=raw.decode().splitlines()
        rep["merger"]["files"][fn]={"blob":git(["rev-parse",h+":"+fn]).decode().strip(),"sha256":sha(raw),"matches":[l for l in lines if any(p["head"] in l or ("b"+str(p["number"])+"-"+p["head"][:12]) in l for p in prs)]}
except Exception as e:rep["gaps"].append(["merger",str(e)])
try:
    ars=json.loads(gh(UP,"actions/artifacts?name=bcensus&per_page=6"))["artifacts"]
    for ar in ars:
        if ar["expired"]:continue
        wr=json.loads(gh(UP,"actions/runs/"+str(ar["workflow_run"]["id"])))
        if wr["path"]==".github/workflows/batch-check.yml" and wr["head_branch"]=="main" and wr["event"] in ("push","workflow_dispatch","schedule") and wr["repository"]["full_name"]==wr["head_repository"]["full_name"]==UP:break
    raw=gh(UP,"actions/artifacts/"+str(ar["id"])+"/zip");assert "sha256:"+sha(raw)==ar["digest"]
    rep["census"]={"artifact":ar["id"],"sha256":sha(raw),"origin_run":wr["id"],"created_at":ar["created_at"],"members":{}}
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        for fn in z.namelist():
            lines=z.read(fn).decode(errors="replace").splitlines()
            matches=[l for l in lines if any(p["head"] in l for p in prs)]
            rep["census"]["members"][fn]={"lines":len(lines),"hits":matches}
except Exception as e:rep["gaps"].append(["census",str(e)])
raw=(json.dumps(rep,ensure_ascii=True,indent=2)+"\n").encode();pathlib.Path("disposition-and-original-patch.json").write_bytes(raw)
b=base64.b64encode(gzip.compress(raw,mtime=0)).decode();print("W40_DISP_SHA",sha(raw))
for i in range(0,len(b),6000):print("W40_DISP_CHUNK",i//6000,b[i:i+6000])