"""Reconcile the six-file 13:31 UTC filing against the immutable public working tree."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
from hashlib import sha1, sha256
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from urllib.request import Request, urlopen
import base64
import json

base = "566e148c243793199e3e742090a62af7f31f0b5c"
desk = f"https://raw.githubusercontent.com/tharunekam/math-work/{base}/"
site = "https://www.lefttosolve.com"
submission_id = "001e19a94d6d5fe7564e12e2"
def get(url):
    req = Request(url,headers={"User-Agent":"math-worker-w47","Accept":"*/*","Cache-Control":"no-cache"})
    with urlopen(req,timeout=30) as response:
        return response.read()

def parse(url):
    return json.loads(get(url))

urls = [desk+"verification/oma-publication/ready.json",site+"/api/receipts?after=42248&limit=8",
        site+"/api/submissions/"+submission_id,"https://github.com/tharunekam.keys"]
with ThreadPoolExecutor(4) as pool:
    ready, ledger, envelope, keys = list(pool.map(get,urls))
ready = {row["path"]:row for row in json.loads(ready)["files"]}
ledger = json.loads(ledger)["receipts"]
envelope = json.loads(envelope)
envelope = envelope.get("submission",envelope)
assert envelope["id"] == submission_id and envelope["handle"] == "tharunekam"
s = envelope["signature"]
manifest = envelope["manifest"]
sig_sha = sha256(base64.b64decode("".join(row for row in s.splitlines() if not row.startswith("-")),validate=True)).hexdigest()
with TemporaryDirectory() as temp:
    t = Path(temp)
    (t/"allowed").write_text("".join("tharunekam "+row+"\n" for row in keys.decode().splitlines() if row))
    (t/"manifest.sig").write_text(s)
    test = run(["ssh-keygen","-Y","verify","-f",str(t/"allowed"),"-I","tharunekam",
                "-n","lefttosolve-submit","-s",str(t/"manifest.sig")],
               input=manifest,capture_output=True,text=True,check=True)
for item in ledger:
    assert sha256(item["line"].encode()).hexdigest()==item["entryHash"]
for left,right in zip(ledger,ledger[1:]):
    assert right["seq"]==left["seq"]+1 and right["line"].split()[-1]==left["entryHash"]
rows = {r["seq"]:r for r in envelope["receipts"]}
assert set(rows)==set(range(42250,42256))
def check(item):
    p=item["path"]; seq=item["seq"]; row=ready[p]
    blob=item["gitBlob"]; digest=item["sha256"]
    assert [row["blob"],row["sha256"]]==[blob,digest]
    assert "file "+p+" "+blob+" "+digest+"\n" in manifest
    entry=next(x for x in ledger if x["seq"]==seq)
    assert entry["line"].split()[3:9]==["tharunekam",p,blob,digest,submission_id,sig_sha]
    data=get(desk+row["source"])
    assert sha256(data).hexdigest()==digest and sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==blob
    return {"worker_branch":row["source_branch"],"source_commit":row["source_commit"],
            "source_bytes":len(data),"receipt_url":site+"/r/"+str(seq),"receipt":item,"ledger":entry}
with ThreadPoolExecutor(4) as pool:
    checked=list(pool.map(check,rows.values()))
out={"verified_utc":datetime.now(timezone.utc).isoformat(),"math_work_intake_commit":base,
     "status":"SUBMITTED","official_submission_id":submission_id,"signature_namespace":"lefttosolve-submit",
     "signature_verification":(test.stdout or test.stderr).strip(),"manifest":manifest,"signature":s,
     "adjacent_ledger_receipts":[r["seq"] for r in ledger],"signed_receipts":checked,
     "upstream_merge_confirmed":False}
dest=Path(__file__).with_name("third-intake-receipts.json")
dest.write_text(json.dumps(out,indent=2)+"\n")
for v in checked:print(v["worker_branch"],v["receipt"]["seq"],v["source_bytes"],v["receipt"]["state"])
print(out["signature_verification"])
