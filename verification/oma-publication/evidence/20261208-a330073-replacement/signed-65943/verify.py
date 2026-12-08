"""Authenticate the exact public signed shorter-proof receipt against the accepted W9061628 bytes."""
import base64, datetime, hashlib, json, os, pathlib, re, subprocess, time
import urllib.error, urllib.parse, urllib.request
site = "https://lefttosolve.com"
api = "https://api.github.com"
out = pathlib.Path("signed-65943")
out.mkdir(exist_ok=True)
target = "proofs/oeis-a330073.R1.H1.R1.H1.lean"
targets = {target}
expected = {target: ("4d9621b2afa70d63667e1005b064896fa78e84b9", "c7ed0d72bacc81668efa2a2331a8be935aede6337a9ce831e16a3c37dc3cd4b4")}
def get(url, accept="application/json"):
    headers={"Accept":accept,"User-Agent":"open-math-agents-replacement-signed-accounting/1"}
    if urllib.parse.urlsplit(url).hostname=="api.github.com":
        headers.update({"Authorization":"Bearer "+os.environ["GH_TOKEN"],"X-GitHub-Api-Version":"2022-11-28"})
    for retry in range(3):
        try:
            req=urllib.request.Request(url,headers=headers)
            with urllib.request.urlopen(req,timeout=35) as res:
                return res.read()
        except Exception:
            if retry==2: raise
            time.sleep(retry+1)
def record(name,raw):
    (out/name).write_bytes(raw)
    return hashlib.sha256(raw).hexdigest()
def document(url,name):
    raw=get(url);record(name,raw);return json.loads(raw)
def gh(path):
    return json.loads(get(api+path))

def ledger(after,limit):
    page=document(site+f"/api/receipts?after={after}&limit={limit}",f"ledger-after-{after}.json")
    previous=None; matched=[]
    for row in page["receipts"]:
        raw=row["line"].encode()
        assert hashlib.sha256(raw).hexdigest()==row["entryHash"]
        ver,seq,received,handle,path,blob,sha,batch,sigdigest,prev=row["line"].split()
        seq=int(seq)
        assert ver=="r1" and seq==row["seq"]
        if previous: assert seq==previous[0]+1 and prev==previous[1]
        previous=(seq,row["entryHash"])
        if path in targets or seq==65943:
            matched.append(dict(seq=seq,receivedAt=received,handle=handle,path=path,gitBlob=blob,sha256=sha,submission=batch,sigDigest=sigdigest,entryHash=row["entryHash"],previous=prev))
    return page["head"],matched
head, rows = ledger(65941, 3)
byseq = {row["seq"]: row for row in rows if row["seq"] == 65943}
assert set(byseq) == {65943}
assert byseq[65943]["path"] == target and byseq[65943]["handle"] == "tharunekam"
assert (byseq[65943]["gitBlob"], byseq[65943]["sha256"]) == expected[target]
batches={}
for item in byseq.values():
    bid=item["submission"]
    if bid in batches: continue
    assert re.fullmatch("[a-f0-9]+",bid)
    b=document(site+"/api/submissions/"+bid,"envelope-"+bid+".json")
    assert b["id"]==bid and re.fullmatch(r"[A-Za-z0-9-]+",b["handle"])
    manifest=b["manifest"].encode(); armored=b["signature"].encode()
    decoded=base64.b64decode(b"".join(armored.strip().splitlines()[1:-1]),validate=True)
    digest=hashlib.sha256(decoded).hexdigest()
    assert digest==item["sigDigest"]
    record(bid+".manifest",manifest);record(bid+".sshsig",armored)
    public=get("https://github.com/"+b["handle"]+".keys","text/plain")
    record(bid+".github.keys",public)
    keydata=public.decode().splitlines()
    allow=out/(bid+".allowed-signers")
    allow.write_text("".join(b["handle"]+" "+k+"\n" for k in keydata if k.strip()))
    verify=subprocess.run(["ssh-keygen","-Y","verify","-f",str(allow),"-I",b["handle"],"-n","lefttosolve-submit","-s",str(out/(bid+".sshsig"))],input=manifest,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    record(bid+".ssh-verification.log",verify.stdout)
    batches[bid]={"handle":b["handle"],"agent":b.get("agent"),"model":b.get("model"),"receivedAt":b.get("receivedAt"),"state":b.get("state"),"rejected":b.get("rejected"),"signature_digest":digest,"signature_verified_against_current_github_keys":verify.returncode==0,"verification_output":verify.stdout.decode().strip(),"manifest_sha256":hashlib.sha256(manifest).hexdigest(),"manifest_headers":[l for l in b["manifest"].splitlines() if not l.startswith("file ")],"receipt_count":len(b.get("receipts",[])),"all_manifest_paths":[l.split()[1] for l in b["manifest"].splitlines() if l.startswith("file ")]}
    for row in byseq.values():
        if row["submission"]!=bid: continue
        line="file "+row["path"]+" "+row["gitBlob"]+" "+row["sha256"]
        assert line in b["manifest"].splitlines()
        assert row["sigDigest"]==digest
        enr=next(e for e in b["receipts"] if e["seq"]==row["seq"])
        assert all(enr[k]==row[k] for k in ["path","handle","gitBlob","sha256","entryHash"])
        row["envelope_row"]=enr
        row["matches_stock_accepted_bytes"]=expected.get(row["path"])==(row["gitBlob"],row["sha256"])

assert byseq[65943]["matches_stock_accepted_bytes"]
assert all(row["signature_verified_against_current_github_keys"] for row in batches.values())
query = urllib.parse.urlencode({"paths":target,"view":"earliest"})
views = {}
for endpoint, author in (("queue",""),("pending","lefttosolve2"),("pending","tharunekam")):
    key=endpoint+("-"+author if author else "")
    views[key]=document(site+"/api/"+endpoint+"?"+query+("&by="+author if author else ""),key+".json")
desk=document(site+"/api/problems/oeis-a330073.R1.H1.R1.H1","desk.json")
assert desk["proofFile"] == target
result={"observed":datetime.datetime.now(datetime.timezone.utc).isoformat(),"ledger_head":head,
    "record":byseq[65943],"batches":batches,"earliest":{k:v["earliest"] for k,v in views.items()},
    "canonical_incumbent":desk.get("solution"),"native_job":147489578030,"intake_pr":623}
record("summary.json",(json.dumps(result,indent=2)+"\n").encode())
print("A330_SIGNED_ENVELOPE "+json.dumps(result,sort_keys=True,separators=(",",":")))
for file in sorted(out.iterdir()):
    raw=file.read_bytes()
    print("A330_SIGNED_FILE "+json.dumps({"name":file.name,"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}))
    for offset in range(0,len(raw),2600):
        print("A330_SIGNED_CHUNK "+json.dumps({"name":file.name,"offset":offset,"base64":base64.b64encode(raw[offset:offset+2600]).decode()}))
