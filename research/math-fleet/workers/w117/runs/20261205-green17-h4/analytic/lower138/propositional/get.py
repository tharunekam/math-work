"""Download same-run build archives through the GitHub API and authenticate ZIP metadata."""
import argparse, hashlib, json, os, pathlib, shutil, urllib.request, zipfile
p=argparse.ArgumentParser();p.add_argument("artifact");p.add_argument("member");p.add_argument("out",type=pathlib.Path);a=p.parse_args()
root="https://api.github.com/repos/"+os.environ["GITHUB_REPOSITORY"]+"/actions"
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"User-Agent":"green17-kernel-receipts","Accept":"application/vnd.github+json"}
def get(url):return urllib.request.urlopen(urllib.request.Request(url,headers=headers),timeout=180)
with get(root+"/runs/"+os.environ["GITHUB_RUN_ID"]+"/artifacts?per_page=100") as r:ls=json.load(r)["artifacts"]
found=[m for m in ls if m["name"]==a.artifact];assert len(found)==1
m=found[0];tmp=a.out.with_suffix(".download.zip")
with get(m["archive_download_url"]) as payload,tmp.open("wb") as w:shutil.copyfileobj(payload,w)
with tmp.open("rb") as f:d=hashlib.file_digest(f,"sha256").hexdigest()
assert tmp.stat().st_size==m["size_in_bytes"] and m["digest"]=="sha256:"+d
with zipfile.ZipFile(tmp) as archive:
    assert archive.testzip() is None
    raw=archive.read(a.member)
a.out.write_bytes(raw);tmp.unlink()
print(a.artifact,d,a.member,hashlib.sha256(raw).hexdigest(),flush=True)
