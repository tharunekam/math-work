"""Re-verify a terminal proof artifact and export a deterministic compressed archive of all sources and receipts."""
import base64
import hashlib
from io import BytesIO
import json
import lzma
import os
from pathlib import Path
import re
import sys
import time
import tarfile
from urllib.request import Request,urlopen
from zipfile import ZipFile

def get(path):
    req=Request("https://api.github.com/repos/tharunekam/math-work/actions/"+path,
                headers={"User-Agent":"W40-receipt-export","Accept":"application/vnd.github+json"})
    req.add_unredirected_header("Authorization","Bearer "+os.environ["GH_TOKEN"])
    with urlopen(req,timeout=180) as f:
        return f.read()
def h(raw):return hashlib.sha256(raw).hexdigest()
mode=sys.argv[1];run=int(sys.argv[2]);head=sys.argv[3];job=int(sys.argv[4]);sha=sys.argv[5]
assert mode in ["archived","physical"]
for _ in range(240):
    j=next(x for x in json.loads(get(f"runs/{run}/jobs?per_page=100"))["jobs"] if x["id"]==job)
    if j["status"]=="completed":break
    time.sleep(20)
else: raise TimeoutError("proof job still pending")
assert j["run_id"]==run and j["conclusion"]=="success" and j["name"]=="canonical ("+mode+")" and json.loads(get(f"runs/{run}"))["head_sha"]==head
a=[x for x in json.loads(get(f"runs/{run}/artifacts?per_page=100"))["artifacts"] if x["name"]=="minimal147-canonical-"+mode]
assert len(a)==1;a=a[0]
data=get("artifacts/"+str(a["id"])+"/zip");assert len(data)==a["size_in_bytes"] and a["digest"]=="sha256:"+h(data)
with ZipFile(BytesIO(data)) as z:
    assert z.testzip() is None
    fs={p:z.read(p) for p in z.namelist() if not p.endswith("/")}
assert all("/" not in k for k in fs)
report=json.loads(fs["canonical.json"]);records=json.loads(fs["progress.json"])
assert report["run"]==run and report["head"]==head and report["mode"]==mode and report["source_sha256"]==sha
for name,r in records.items():
    assert h(fs[name+".lean"])==r["source_sha256"] and json.loads(fs[name+".json"])==r
    assert r["exit"]==0 and not r["stderr"] and "warning:" not in r["stdout"] and "sorryAx" not in r["stdout"]
assert report["final"]==records["ActualCanonical"]
assert h(fs["ActualCanonical.olean"])==records["ActualCanonical"]["olean_sha256"]
raw=next(v for k,v in fs.items() if k.startswith("Erdos107.") and k.endswith(".lean"))
assert h(raw)==sha and lzma.decompress(next(v for k,v in fs.items() if k.endswith(".lean.xz")))==raw
assert h(fs["prerequisite-receipt.json"])==report["prerequisite_sha256"]
br=BytesIO()
with tarfile.open(fileobj=br,mode="w",format=tarfile.USTAR_FORMAT) as tar:
    for name,buf in sorted(fs.items()):
        info=tarfile.TarInfo(name);info.size=len(buf);info.mode=0o644;info.mtime=0
        tar.addfile(info,BytesIO(buf))
blob=lzma.compress(br.getvalue(),preset=6)
manifest=dict(job=job,run=run,head=head,artifact_id=a["id"],artifact_sha256=h(data),artifact_bytes=len(data),mode=mode,
              package_files=len(fs),package_sha256=h(blob),package_bytes=len(blob),root=report,
              archive_git_blob=hashlib.sha1(b"blob "+str(len(blob)).encode()+b"\0"+blob).hexdigest(),
              module_manifest={n:{"source_sha256":v["source_sha256"],"olean_sha256":v["olean_sha256"]} for n,v in sorted(records.items())})
encoded=base64.b64encode(blob).decode()
for n,i in enumerate(range(0,len(encoded),4096)):
    print("W40_CANONICAL_BUNDLE_"+str(n).zfill(3)+"="+encoded[i:i+4096])
print("W40_CANONICAL_BUNDLE_MANIFEST "+json.dumps(manifest,separators=(",",":")),flush=True)
