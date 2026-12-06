import base64
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from urllib.error import HTTPError
from urllib.parse import urlencode
from urllib.request import Request, urlopen

def observe(label, url):
    result={"label":label,"url":url,"requested_at":datetime.now(timezone.utc).isoformat()}
    try:
        request=Request(url,headers={"User-Agent":"math-work-publication-audit/1.0","Accept":"application/json"})
        try:
            response=urlopen(request,timeout=35)
        except HTTPError as error:
            response=error
        with response:
            body=response.read()
            result.update(status=response.status,final_url=response.url,headers=dict(response.headers),
                          bytes=len(body),sha256=hashlib.sha256(body).hexdigest(),
                          body_base64=base64.b64encode(body).decode())
        try:
            result["parsed"]=json.loads(body)
        except (ValueError,UnicodeDecodeError):
            pass
    except Exception as error:
        result["error"]=repr(error)
    result["finished_at"]=datetime.now(timezone.utc).isoformat()
    return result

paths=",".join([
    "proofs/Erdos64.erdos_64.R2.H2.R1.H2.R1.H1.lean",
    "proofs/opg-exact-colorings-of-graphs.R2.H1.R1.H1.lean",
    "proofs/opg-exact-colorings-of-graphs.R2.H1.R1.H2.lean",
])
requests=[("receipt-"+str(seq),"https://lefttosolve.com/r/"+str(seq))
          for seq in [45971,36648,43838,44176,44177,44178]]
requests.extend([
    ("queue-three","https://lefttosolve.com/api/queue?"+urlencode({"view":"earliest","paths":paths})),
    ("pending-three","https://lefttosolve.com/api/pending?"+urlencode({"view":"earliest","by":"tharunekam","paths":paths})),
    ("public-keys","https://github.com/tharunekam.keys"),
])
with ThreadPoolExecutor(max_workers=4) as executor:
    observations=list(executor.map(lambda item:observe(*item),requests))
by_label={row["label"]:row for row in observations}
receipt=by_label["receipt-45971"].get("parsed",{})
submission=receipt.get("submission")
audit={"signature_checked":False}
if isinstance(submission,str) and re.fullmatch(r"/api/submissions/[0-9a-f]+",submission):
    envelope_row=observe("submission-45971","https://lefttosolve.com"+submission)
    observations.append(envelope_row)
    envelope=envelope_row.get("parsed",{})
    try:
        manifest=envelope["manifest"].encode("utf-8")
        signature=envelope["signature"].encode("utf-8")
        key_body=base64.b64decode(by_label["public-keys"]["body_base64"])
        keys=key_body.decode().splitlines()
        fingerprints=[]
        for key in keys:
            fields=key.split()
            fingerprints.append("SHA256:"+base64.b64encode(hashlib.sha256(base64.b64decode(fields[1])).digest()).decode().rstrip("="))
        audit.update(manifest_sha256=hashlib.sha256(manifest).hexdigest(),signature_sha256=hashlib.sha256(signature).hexdigest(),
                     key_fingerprints=fingerprints,ssh_keygen=shutil.which("ssh-keygen"))
        expected="file proofs/Erdos64.erdos_64.R2.H2.R1.H2.R1.H1.lean 83dfec4461cba4cf0695d64d175070532eafb3f4 9703afa27c41629355ca9aa44e9d2cdf5825e4271a3772daaa80741396799891"
        file_lines=[line for line in manifest.decode().splitlines() if line.startswith("file ")]
        assert expected in file_lines
        assert envelope["handle"]=="tharunekam"
        assert receipt["handle"]=="tharunekam" and receipt["seq"]==45971
        assert receipt["path"]=="proofs/Erdos64.erdos_64.R2.H2.R1.H2.R1.H1.lean"
        row=next(item for item in envelope["receipts"] if item["seq"]==45971)
        assert row["gitBlob"]=="83dfec4461cba4cf0695d64d175070532eafb3f4"
        assert row["sha256"]=="9703afa27c41629355ca9aa44e9d2cdf5825e4271a3772daaa80741396799891"
        armor=envelope["signature"].splitlines()
        decoded=base64.b64decode("".join(line for line in armor if not line.startswith("-----")))
        assert hashlib.sha256(decoded).hexdigest()==row["sigDigest"]
        audit.update(exact_source_match=True,signature_decoded_sha256=hashlib.sha256(decoded).hexdigest(),
                     submission_id=envelope["id"],receipt_state=row.get("state"),file_count=len(file_lines))
        if audit["ssh_keygen"]:
            directory=Path("/workspace/scratch/1c41aaaeb7a7/new-run/w243-signed-review")
            directory.mkdir(parents=True,exist_ok=True)
            (directory/"allowed_signers").write_text("".join("tharunekam "+key+"\n" for key in keys if key.strip()))
            (directory/"signature").write_bytes(signature)
            process=subprocess.run([audit["ssh_keygen"],"-Y","verify","-f",str(directory/"allowed_signers"),
                                    "-I","tharunekam","-n","lefttosolve-submit","-s",str(directory/"signature")],
                                   input=manifest,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=30)
            audit.update(signature_checked=True,signature_exit=process.returncode,
                         signature_stdout=process.stdout.decode(),signature_stderr=process.stderr.decode())
            assert process.returncode==0
    except Exception as error:
        audit["error"]=repr(error)
else:
    audit["error"]="Original receipt did not expose a valid submission reference"
print(json.dumps({"observations":observations,"audit":audit}))

