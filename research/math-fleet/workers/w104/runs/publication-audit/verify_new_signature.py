from datetime import datetime, timezone
from pathlib import Path
from tempfile import TemporaryDirectory
from urllib.request import Request, urlopen
import argparse, hashlib, json, subprocess

def fetch(url):
    with urlopen(Request(url,headers={"User-Agent":"Open-Math-Research"}),timeout=35) as response:
        return response.read()

def verify(submission,bindings,dir):
    handle="tharunekam"
    target="https://lefttosolve.com/api/submissions/"+submission
    raw=fetch(target)
    receipt=json.loads(raw)
    assert receipt["id"]==submission and receipt["handle"]==handle and receipt["state"]=="live"
    archive=json.loads(bindings.read_bytes())
    records=archive.get("rows",archive.get("sources")) if isinstance(archive,dict) else archive
    sources={r["path"]:r for r in records}
    keys=subprocess.check_output(["curl","-fsSL","--retry","2","--max-time","25",
                                  "https://github.com/"+handle+".keys"]).decode().splitlines()
    manifest=receipt["manifest"].encode()
    with TemporaryDirectory() as temp:
        root=Path(temp)
        accepts=[handle+' namespaces="lefttosolve-submit" '+" ".join(key.split()[:2]) for key in keys
                 if len(key.split())>=2 and key.split()[0] in {"ssh-rsa","ssh-ed25519",
                   "ecdsa-sha2-nistp256","ecdsa-sha2-nistp384","ecdsa-sha2-nistp521"}]
        (root/"permitted").write_text("\n".join(accepts)+"\n")
        (root/"signature").write_text(receipt["signature"])
        checked=subprocess.run(["ssh-keygen","-Y","verify","-f",str(root/"permitted"),"-I",handle,
                       "-n","lefttosolve-submit","-s",str(root/"signature")],input=manifest,
                       capture_output=True,check=True)
    signed_rows=[line.split(" ") for line in receipt["manifest"].splitlines() if line.startswith("file ")]
    if not all(len(row)==4 for row in signed_rows):
        raise ValueError("unexpected signed file-record format")
    signed={path:(blob,sha) for _,path,blob,sha in signed_rows}
    if len(signed)!=len(signed_rows):
        raise ValueError("duplicate signed file path")
    bound=[]
    for item in receipt["receipts"]:
        row=sources[item["path"]]
        assert row["sha256"]==item["sha256"] and row["blob"]==item["gitBlob"]
        assert signed[row["path"]]==(row["blob"],row["sha256"])
        worker=row.get("worker") or row["source_branch"].rsplit("/",1)[-1]
        bound.append({"worker":worker,"path":row["path"],"receipt":item["seq"],
                      "git_blob":row["blob"],"sha256":row["sha256"],"state":item["state"],
                      "entry_hash":item["entryHash"],"signed_manifest_digest":item["sigDigest"]})
    out={"as_of":datetime.now(timezone.utc).isoformat(),"id":submission,"handle":handle,
         "submission_url":target,"received_at":receipt["received_at"],"rejected":receipt["rejected"],
         "file_count":len(bound),"signed_manifest_sha256":hashlib.sha256(manifest).hexdigest(),
         "raw_receipt_sha256":hashlib.sha256(raw).hexdigest(),"namespace":"lefttosolve-submit",
         "public_keys":"https://github.com/"+handle+".keys","verification_exit":checked.returncode,
         "signature_check":(checked.stdout+checked.stderr).decode().strip(),"files":bound}
    (dir/("SIGNATURE-"+submission+".json")).write_text(json.dumps(out,indent=2)+"\n")
    print(out["file_count"],out["verification_exit"],out["signature_check"],flush=True)

if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("submission")
    ap.add_argument("--bindings",type=Path,required=True)
    ap.add_argument("--out",type=Path,required=True)
    args=ap.parse_args()
    verify(args.submission,args.bindings,args.out)
