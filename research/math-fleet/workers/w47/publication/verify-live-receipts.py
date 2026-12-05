"""Verify public signed manifest bytes and the published per-file ledger records."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import urllib.request


def fetch(url):
    with urllib.request.urlopen(urllib.request.Request(url,headers={"User-Agent":"Mozilla/5.0","Accept":"application/json"}),timeout=15) as response:
        return json.load(response)

def verify(batch, intake, key_lines):
    assert batch["state"]=="live" and batch["handle"]=="tharunekam"
    manifest=batch["manifest"];sig=batch["signature"]
    lines=manifest.splitlines()
    assert "handle tharunekam" in lines
    mh={}
    for line in lines:
        if line.startswith("file "):
            _,path,blob,digest=line.split()
            assert path not in mh
            mh[path]=[blob,digest]
    assert len(mh)==len(batch["receipts"])==batch["accepted"]
    signer_result=None
    with tempfile.TemporaryDirectory() as td:
        p=Path(td)/"signature";p.write_text(sig)
        cmd=["ssh-keygen","-Y","check-novalidate","-n","lefttosolve-submit","-s",str(p)]
        z=subprocess.run(cmd,input=manifest.encode(),capture_output=True,check=True)
        if key_lines:
            allowed=Path(td)/"allowed_signers"
            allowed.write_text("".join("tharunekam "+k+"\n" for k in key_lines))
            z=subprocess.run(["ssh-keygen","-Y","verify","-f",str(allowed),"-I","tharunekam","-n","lefttosolve-submit","-s",str(p)],input=manifest.encode(),capture_output=True,check=True)
        signer_result=(z.stdout+z.stderr).decode().strip()
    previous=None;verified=[]
    for rec in sorted(batch["receipts"],key=lambda v:v["seq"]):
        fields=[rec[k] for k in ("seq","receivedAt","handle","path","gitBlob","sha256","submission","sigDigest","prevHash")]
        line="r1 "+" ".join(map(str,fields))
        assert hashlib.sha256(line.encode()).hexdigest()==rec["entryHash"]
        if previous is not None and previous["seq"]+1==rec["seq"]:
            assert previous["entryHash"]==rec["prevHash"]
        assert rec["submission"]==batch["id"] and rec["handle"]==batch["handle"]
        assert mh[rec["path"]]==[rec["gitBlob"],rec["sha256"]]
        assert intake[rec["path"]]==rec["gitBlob"]
        previous=rec
        verified.append({k:rec[k] for k in ("seq","path","gitBlob","sha256","entryHash","state")})
    return {"submission":batch["id"],"received_at":batch["received_at"],"provider_handle":batch["handle"],"signer_check":signer_result,"used_github_published_keys":bool(key_lines),"files_received":len(verified),"rejected_at_intake":batch["rejected"],"entries":verified}

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("intake",type=Path)
    parser.add_argument("out",type=Path)
    parser.add_argument("batch_ids",nargs="+")
    args=parser.parse_args()
    source=json.loads(args.intake.read_text())
    intake={r["path"]:r["blob"] for r in (source["files"] if isinstance(source,dict) else source)}
    try:
        keys=[r["key"] for r in fetch("https://api.github.com/users/tharunekam/keys")]
    except OSError:
        try:
            request=urllib.request.Request("https://github.com/tharunekam.keys",headers={"User-Agent":"Mozilla/5.0"})
            with urllib.request.urlopen(request,timeout=12) as response:
                keys=[line for line in response.read().decode().splitlines() if line.startswith(("ssh-","ecdsa-","sk-"))]
        except OSError:
            keys=[]
    checks=[]
    for batch_id in args.batch_ids:
        b=fetch("https://www.lefttosolve.com/api/submissions/"+batch_id)
        assert b["id"]==batch_id
        checks.append(verify(b,intake,keys))
    args.out.write_text(json.dumps(checks,indent=2)+"\n")
    print([(c["submission"],c["files_received"],c["used_github_published_keys"]) for c in checks])
if __name__=="__main__":main()
