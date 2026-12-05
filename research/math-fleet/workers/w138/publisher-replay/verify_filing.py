"""Verify official chain entries and the OpenSSH signature on one public signed batch."""
import argparse
import hashlib
import json
import re
import subprocess
import tempfile
from pathlib import Path
from urllib.request import Request, urlopen

def download(url):
    with urlopen(Request(url,headers={"User-Agent":"Fleet-signed-receipt-verifier"}),timeout=15) as f:
        return f.read()

def verify(batch,expected,keys):
    assert batch["state"]=="live" and batch["handle"]=="tharunekam"
    assert re.fullmatch(r"[0-9a-f]{24}",batch["id"])
    manifest=batch["manifest"].encode()
    signature=batch["signature"].encode()
    groups={words[1]:(words[2],words[3]) for words in map(str.split,batch["manifest"].splitlines()) if words and words[0]=="file"}
    assert len(groups)==len([s for s in batch["manifest"].splitlines() if s.startswith("file ")])
    assert any(line=="handle tharunekam" for line in batch["manifest"].splitlines())
    allowed=[key for key in keys.decode().splitlines() if key.startswith(("ssh-","ecdsa-","sk-"))]
    assert allowed
    with tempfile.TemporaryDirectory() as name:
        folder=Path(name);(folder/"keys").write_text("".join("tharunekam "+key+"\n" for key in allowed))
        (folder/"manifest.sig").write_bytes(signature)
        result=subprocess.run(["ssh-keygen","-Y","verify","-n","lefttosolve-submit","-I","tharunekam","-f",str(folder/"keys"),"-s",str(folder/"manifest.sig")],input=manifest,capture_output=True)
        if result.returncode:raise ValueError(result.stderr.decode())
    rows={r["path"]:r for r in batch["receipts"]}
    out=[]
    for path,(blob,digest) in expected.items():
        row=rows[path];assert groups[path]==(blob,digest)
        assert row["handle"]=="tharunekam" and row["submission"]==batch["id"] and (row["gitBlob"],row["sha256"])==(blob,digest)
        rec=json.loads(download("https://lefttosolve.com/r/"+str(row["seq"])))
        line=rec["line"].split()
        assert line[0]=="r1" and int(line[1])==row["seq"] and line[2]==row["receivedAt"] and line[3:7]==["tharunekam",path,blob,digest]
        assert line[7:10]==[batch["id"],row["sigDigest"],row["prevHash"]]
        assert hashlib.sha256(rec["line"].encode()).hexdigest()==row["entryHash"]
        out.append({"path":path,"seq":row["seq"],"state":row["state"],"blob":blob,"sha256":digest,"entry_hash":row["entryHash"]})
    return {"batch":batch["id"],"handle":"tharunekam","signed_at":batch["received_at"],"signature":result.stdout.decode().strip(),"manifest_sha256":hashlib.sha256(manifest).hexdigest(),"member_receipts":out,"other_batch_members":sorted(set(groups)-set(expected))}
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("submission")
    parser.add_argument("--expected",type=Path,default=Path(__file__).parent/"staged/manifest.json")
    parser.add_argument("--keys",type=Path)
    parser.add_argument("--out",type=Path,required=True)
    a=parser.parse_args()
    packet=json.loads(a.expected.read_text());raw=packet["files"]
    if isinstance(raw,list):expected={v["path"]:(v["blob"],v["sha256"]) for v in raw}
    else:expected={k:(v["blob"],v["sha256"]) for k,v in raw.items()}
    batch=json.loads(download("https://lefttosolve.com/api/submissions/"+a.submission))
    keys=a.keys.read_bytes() if a.keys else download("https://github.com/tharunekam.keys")
    report=verify(batch,expected,keys)
    a.out.write_text(json.dumps(report,indent=2)+"\n");print(report["batch"],len(report["member_receipts"]),report["signature"])
if __name__=="__main__":main()
