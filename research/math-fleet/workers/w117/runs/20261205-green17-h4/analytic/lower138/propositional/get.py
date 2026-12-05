"""Download same-run build archives through the GitHub API and authenticate ZIP metadata."""
import argparse, hashlib, json, os, pathlib, shutil, time, urllib.request, zipfile
p=argparse.ArgumentParser();p.add_argument("artifact");p.add_argument("member");p.add_argument("out",type=pathlib.Path);p.add_argument("--run");p.add_argument("--sha256");a=p.parse_args()
root="https://api.github.com/repos/"+os.environ["GITHUB_REPOSITORY"]+"/actions"
headers={"User-Agent":"green17-kernel-receipts","Accept":"application/vnd.github+json"}
def get(url):
    request=urllib.request.Request(url,headers=headers)
    request.add_unredirected_header("Authorization","Bearer "+os.environ["GH_TOKEN"])
    return urllib.request.urlopen(request,timeout=240)
with get(root+"/runs/"+(a.run or os.environ["GITHUB_RUN_ID"])+"/artifacts?per_page=100") as r:ls=json.load(r)["artifacts"]
found=[m for m in ls if m["name"]==a.artifact];assert len(found)==1
m=found[0];tmp=a.out.with_suffix(".download.zip")
with get(m["archive_download_url"]+"?run_receipt="+str(time.time_ns())) as payload,tmp.open("wb") as w:shutil.copyfileobj(payload,w)
with tmp.open("rb") as f:d=hashlib.file_digest(f,"sha256").hexdigest()
assert tmp.stat().st_size==m["size_in_bytes"] and m["digest"]=="sha256:"+d
if a.sha256:assert d==a.sha256
with zipfile.ZipFile(tmp) as archive:
    assert archive.testzip() is None
    raw=archive.read(a.member)
a.out.write_bytes(raw);tmp.unlink()
print(a.artifact,d,a.member,hashlib.sha256(raw).hexdigest(),flush=True)
