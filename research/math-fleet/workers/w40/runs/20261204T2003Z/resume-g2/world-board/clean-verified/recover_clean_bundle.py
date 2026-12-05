import base64,hashlib,io,json,pathlib,subprocess,zipfile
import os,time,urllib.request,urllib.error
def fetch(suffix):
    url="https://api.github.com/repos/tharunekam/math-work/actions/"+suffix
    for attempt in range(5):
        request=urllib.request.Request(url,headers={"User-Agent":"W40-original-receipt","Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"})
        try:
            with urllib.request.urlopen(request,timeout=45) as result:
                return result.read()
        except urllib.error.HTTPError as ex:
            retry=ex.headers.get("Retry-After")
            reset=ex.headers.get("X-RateLimit-Reset")
            if ex.code not in (403,429,502,503,504):
                raise
            delay=max(60, int(retry or 0), int(reset or 0)-int(time.time())+5 if ex.code in (403,429) else 0)
            print("Official GitHub response",ex.code,"retry after",delay,"seconds",flush=True)
            time.sleep(delay)
    raise RuntimeError("Original artifact still unavailable")
repo="tharunekam/math-work"
run=47481148458
a=json.loads(fetch("artifacts/15916651154"))
assert a["workflow_run"]["id"]==run and a["workflow_run"]["head_sha"]=="6a4f8222a3ff4e9c69447081c4ab645051475e86"
raw=fetch("artifacts/15916651154/zip")
assert "sha256:"+hashlib.sha256(raw).hexdigest()==a["digest"]
with zipfile.ZipFile(io.BytesIO(raw)) as z:
    names={pathlib.Path(i).name:i for i in z.namelist()}
    bundle=z.read(names["finite-h1.bundle"])
    m=json.loads(z.read(names["verified-branch.json"]))
assert hashlib.sha256(bundle).hexdigest()==m["bundle_sha256"]
assert m["parent"]=="145237ebffad5a6fe10a978467ad068304e4df12" and m["source_blob"]=="38a088050cf584ba139ad5052b0a79d77672273e" and m["source_sha256"]=="74d1313d481b0c5e1a70bf662aad0fb30461cd8cac28795826cf847c83e32e86"
assert m["diff"]==[["A","proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean"]]
m["artifact_id"]=a["id"]
m["artifact_sha256"]=a["digest"]
m["workflow_run"]=run
m["permanent_branch_prerequisite"]=m["parent"]
record=(json.dumps(m,indent=2,sort_keys=True)+"\n").encode()
pathlib.Path("verified-branch.json").write_bytes(record)
pathlib.Path("finite-h1.bundle").write_bytes(bundle)
for prefix,data in [("W40_CLEAN_GIT",bundle),("W40_CLEAN_GIT_META",record)]:
    for i in range(0,len(data),7500):
        print(prefix+"_%03d="%(i//7500)+base64.b64encode(data[i:i+7500]).decode())
    print(prefix+"_SHA256="+hashlib.sha256(data).hexdigest())
