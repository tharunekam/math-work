"""Verify the original W406 and W842 public SSH envelopes and the actual three checked source and verdict files."""
import base64, datetime, hashlib, json, os, pathlib, re, subprocess, time
import urllib.error, urllib.parse, urllib.request
site = "https://lefttosolve.com"
api = "https://api.github.com"
out = pathlib.Path("signed-66960-66962")
out.mkdir(exist_ok=True)
data=json.loads((pathlib.Path(__file__).resolve().parent/"observed.json").read_bytes())
wanted={r["signed"]["seq"]:r for r in data["files"]}
assert set(wanted)=={66960,66961,66962}
expected={r["path"]:(r["blob"],r["sha256"]) for r in wanted.values()}
targets=set(expected)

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
        if path in targets or seq in wanted:
            matched.append(dict(seq=seq,receivedAt=received,handle=handle,path=path,gitBlob=blob,sha256=sha,submission=batch,sigDigest=sigdigest,entryHash=row["entryHash"],previous=prev))
    return page["head"],matched
head,rows=ledger(66958,5)
byseq={r["seq"]:r for r in rows if r["seq"] in wanted}
assert set(byseq)==set(wanted)
for seq,row in byseq.items():
    registered=wanted[seq]
    assert row["path"]==registered["path"] and row["handle"]=="tharunekam"
    assert (row["gitBlob"],row["sha256"])==expected[row["path"]]
    raw=subprocess.check_output(["git","-C","intake","cat-file","blob","HEAD:"+registered["source"]])
    verdict_raw=subprocess.check_output(["git","-C","intake","cat-file","blob","HEAD:"+registered["receipt"]])
    assert hashlib.sha256(raw).hexdigest()==registered["sha256"]
    assert hashlib.sha1(("blob "+str(len(raw))+"\x00").encode()+raw).hexdigest()==registered["blob"]
    assert hashlib.sha256(verdict_raw).hexdigest()==registered["receipt_sha256"]
    v=json.loads(verdict_raw)
    assert v["file"]==row["path"] and v["verdict"]=="accepted" and v["ok"] is True and v["errors"]==[]
    row["original_worker"]=registered["author_worker"]
    row["stock_verdict_sha256"]=registered["receipt_sha256"]
    row["stock_job"]=registered["checker_run"]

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

assert all(r["matches_stock_accepted_bytes"] for r in byseq.values())
assert all(b["signature_verified_against_current_github_keys"] for b in batches.values())
views={}
for seq,row in byseq.items():
    query=urllib.parse.urlencode({"paths":row["path"],"view":"earliest"})
    view=document(site+"/api/queue?"+query,"queue-"+str(seq)+".json")
    views[str(seq)]=view["earliest"].get(row["path"])
    print("SINGLE_SIGNED_AND_VERIFIED",seq,row["submission"],row["entryHash"],row["gitBlob"],flush=True)
result={"observed":datetime.datetime.now(datetime.timezone.utc).isoformat(),"ledger_head":head,
    "records":byseq,"batches":batches,"earliest":views,"originating_intake":data["intake"],
    "first_observation":data["official_readback"]}
record("summary.json",(json.dumps(result,indent=2)+"\n").encode())
print("TRIAD_SIGNED_ENVELOPE "+json.dumps(result,sort_keys=True,separators=(",",":")),flush=True)
for file in sorted(out.iterdir()):
    raw=file.read_bytes()
    print("TRIAD_SIGNED_FILE "+json.dumps({"name":file.name,"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}),flush=True)
    for offset in range(0,len(raw),2300):
        print("TRIAD_SIGNED_CHUNK "+json.dumps({"name":file.name,"offset":offset,"base64":base64.b64encode(raw[offset:offset+2300]).decode()}),flush=True)
