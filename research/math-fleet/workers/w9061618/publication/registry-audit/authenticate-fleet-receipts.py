"""Authenticate the owner’s active signed entries against the pinned stock manifest."""
import base64
import concurrent.futures
import datetime
import hashlib
import json
import os
import pathlib
import re
import subprocess
import time
import urllib.error
import urllib.request

site = "https://www.lefttosolve.com"
output = pathlib.Path("registered-envelopes")
output.mkdir(exist_ok=True)
first = {
  "45151": "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R1.H4.R1.H1.lean",
  "45152": "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R1.H4.R1.H2.lean",
  "45153": "reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R1.H4.R1.lean",
  "46949": "proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H1.lean",
  "46950": "proofs/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.H2.lean",
  "46951": "proofs/opg-exact-colorings-of-graphs.R2.H1.R1.H1.lean",
  "46952": "reductions/OeisA247824.conjecture_2.R2.H4.R1.H1.R1.H4.R1.lean",
  "47886": "proofs/opg-exact-colorings-of-graphs.R2.H2.R1.H1.lean",
  "52016": "proofs/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.R1.H2.lean",
  "52017": "proofs/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.R1.H3.lean",
  "52018": "proofs/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.R1.H4.lean",
  "52019": "reductions/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.H2.R1.lean",
  "52020": "reductions/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R1.H4.R1.lean",
  "52021": "reductions/Erdos64.erdos_64.R3.H1.R2.H2.R1.H2.R1.H1.R1.H1.R1.lean",
  "52181": "reductions/oeis-a359795.R1.H2.R3.H1.R1.lean",
  "55136": "proofs/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.H1.lean",
  "55137": "reductions/OeisA247824.conjecture_2.R2.H2.R1.H1.R2.lean",
  "57165": "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.H1.lean",
  "58356": "reductions/Erdos687.erdos_687.parts.iii.R3.H1.R1.H1.R2.lean",
  "59222": "proofs/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H2.R1.H3.lean",
  "59223": "proofs/Erdos128.erdos_128.R2.H2.R2.H2.R1.H1.R1.H2.R1.H4.lean",
  "59224": "proofs/Erdos552.erdos_552.parts.ii.R2.H2.R1.H2.R1.H1.lean",
  "59843": "reductions/Green14.W_3_15.R1.H2.R1.H3.R1.H1.R1.H2.R1.H4.R1.lean",
  "60905": "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H3.lean",
  "60906": "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H4.lean",
  "60907": "proofs/Erdos1191.erdos_1191.parts.i.R2.H2.R2.H1.R1.H1.R1.H1.lean",
  "61614": "reductions/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H1.R3.H2.R1.H1.R2.lean",
  "62866": "proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.R1.H1.lean",
  "62974": "proofs/oeis-a290342.R1.H1.lean",
  "62975": "proofs/oeis-a352632.R1.H1.lean",
  "62976": "proofs/oeis-a390799.R1.H1.lean",
  "64043": "proofs/oeis-a075788.R1.H3.R1.H2.lean",
  "64044": "reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H1.R1.H2.R1.H1.R1.lean",
  "64361": "reductions/mo-314229.R1.H2.R2.lean",
  "64505": "proofs/arxiv-2609.07551.R1.H1.R1.H1.lean",
  "64506": "proofs/arxiv-2609.07551.R1.H1.R1.H2.lean",
  "64507": "proofs/arxiv-2609.07551.R1.H2.R1.H2.R1.H2.lean",
  "64508": "reductions/arxiv-2609.07551.R1.H1.R1.lean",
  "64509": "reductions/arxiv-2609.07551.R1.H2.R1.H2.R1.lean",
  "64510": "reductions/arxiv-2609.07551.R1.H2.R1.lean",
  "65009": "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H1.lean",
  "65010": "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H2.R1.H1.R1.H1.lean",
  "65011": "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H1.R1.H2.R1.H2.R1.H1.lean",
  "65606": "proofs/Erdos39.erdos_39.R3.H2.R1.H1.lean",
  "65607": "reductions/Erdos39.erdos_39.R3.H2.R1.lean",
  "65943": "proofs/oeis-a330073.R1.H1.R1.H1.lean",
  "66960": "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.lean",
  "66961": "proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R3.H4.R1.H1.R1.H1.R1.H2.R1.H2.R1.H4.lean",
  "66962": "proofs/opg-exact-colorings-of-graphs.R2.H2.R1.H2.lean"
}
rows = {r["path"]:r for r in json.loads(pathlib.Path("verification/oma-publication/ready.json").read_text(encoding="utf-8"))["files"]}
assert len(first) == 49 and set(first.values()) <= set(rows)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def get(url):
    for attempt in range(4):
        try:
            req=urllib.request.Request(url,headers={"User-Agent":"math-fleet-original-envelope-reconciliation"})
            with urllib.request.urlopen(req,timeout=45) as res:
                return res.read()
        except (OSError,urllib.error.HTTPError):
            if attempt==3: raise
            time.sleep(1+attempt)

def fetch(name,url):
    raw=get(url)
    (output / name).write_bytes(raw)
    return raw

keys = fetch("tharunekam.keys","https://github.com/tharunekam.keys").decode().splitlines()
allow = output / "allowed-signers"
allow.write_bytes("".join("tharunekam "+line+"\n" for line in keys if line.strip()).encode())
expected={int(seq):path for seq,path in first.items()}
# Fetch disjoint narrow windows containing neighboring owned entries, together
# with at least one predecessor so each matching row is checked in a hash chain.
windows=[]
for seq in sorted(expected):
    if windows and seq-windows[-1][1]<=8:
        windows[-1][1]=seq
    else:
        windows.append([seq,seq])

def ledger(window):
    lo,hi=window
    response=json.loads(fetch(f"ledger-{lo}-{hi}.json",site+f"/api/receipts?after={lo-2}&limit={hi-lo+3}"))
    prev=None
    found=[]
    for entry in response["receipts"]:
        ver,n,received,handle,path,blob,digest,batch,sig,previous=entry["line"].split()
        seq=int(n)
        assert ver=="r1" and entry["seq"]==seq and sha(entry["line"].encode())==entry["entryHash"]
        if prev is not None:
            assert previous==prev["entryHash"] and seq==prev["seq"]+1
        if seq in expected and lo<=seq<=hi:
            assert prev is not None and path==expected[seq] and handle=="tharunekam"
            found.append(dict(seq=seq,path=path,handle=handle,receivedAt=received,gitBlob=blob,sha256=digest,submission=batch,sigDigest=sig,entryHash=entry["entryHash"],previous=previous))
        prev=entry
    return found

with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
    found=[v for window in pool.map(ledger,windows) for v in window]
assert {v["seq"] for v in found}==set(expected)
by_batch={}
for row in found:
    by_batch.setdefault(row["submission"],[]).append(row)

def authenticate(item):
    batch,members=item
    assert re.fullmatch("[a-f0-9]{24}",batch)
    env=json.loads(fetch(batch+".envelope.json",site+"/api/submissions/"+batch))
    assert env["handle"]=="tharunekam" and env["id"]==batch
    text=env["manifest"].encode()
    armored=env["signature"].encode()
    keysig=sha(base64.b64decode(b"".join(armored.strip().splitlines()[1:-1]),validate=True))
    sig=output/(batch+".sshsig")
    sig.write_bytes(armored)
    (output/(batch+".manifest")).write_bytes(text)
    verified=subprocess.run(["ssh-keygen","-Y","verify","-f",str(allow),"-I","tharunekam","-n","lefttosolve-submit","-s",str(sig)],input=text,capture_output=True)
    assert verified.returncode==0,(batch,verified.stderr)
    for row in members:
        assert row["sigDigest"]==keysig
        assert "file {path} {gitBlob} {sha256}".format(**row) in env["manifest"].splitlines()
        actual=next(v for v in env["receipts"] if v["seq"]==row["seq"])
        assert all(actual[k]==row[k] for k in ("gitBlob","sha256","handle","path","entryHash"))
        reg=rows[row["path"]]
        row["site"]=actual
        row["stock_blob"]=reg["blob"]
        row["stock_sha256"]=reg["sha256"]
        row["matches_registered_stock"]=reg["blob"]==row["gitBlob"] and reg["sha256"]==row["sha256"]
        row["stock_receipt"]=reg["receipt"]
        row["stock_receipt_sha256"]=reg["receipt_sha256"]
    return {"submission":batch,"manifest_sha256":sha(text),"sshsig_sha256":keysig,"signature_verify_exit":verified.returncode,"stdout":verified.stdout.decode().strip(),"state":env["state"],"receipt_count":len(env["receipts"]),"registered_rows":members}

with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
    batches=list(pool.map(authenticate,sorted(by_batch.items())))
for batch in batches:
    for row in batch["registered_rows"]:
        reduced={k:v for k,v in row.items() if k!="site"}
        reduced["state"]=row["site"].get("state","queued")
        reduced["manifest_sha256"]=batch["manifest_sha256"]
        print("SIGNED_REGISTERED "+json.dumps(reduced,separators=(",",":")),flush=True)
result={"observed":datetime.datetime.now(datetime.timezone.utc).isoformat(),"manifest_commit":"9051e712dde6033249c51b0131ad0f718852a832","original_first_party_run":48129026411,"files":len(found),"batches":batches}
(output/"audit.json").write_bytes((json.dumps(result,indent=2)+"\n").encode())
print("VERIFIED_ENVELOPES",len(found),len(batches),sha((output/"audit.json").read_bytes()),flush=True)
