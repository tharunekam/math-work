"""Read the original W9061598 signed reduction and both dependent paths, retaining existing author custody."""
import base64, datetime, hashlib, json, os, pathlib, re, subprocess, time
import urllib.error, urllib.parse, urllib.request
site = "https://lefttosolve.com"
api = "https://api.github.com"
out = pathlib.Path("signed-64044-current")
out.mkdir(exist_ok=True)
target = "reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H1.R1.H2.R1.H1.R1.lean"
children = ["reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.lean","reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R3.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.lean"]
targets = {target}
expected = {target: ("f6c2aa198460da750ffae43ee95678a032c84ef5", "dae307b16e4a8909e473038b1c2724bd0624a18a3d591e3bb9e096fa8adc4e75")}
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
        if path in targets or seq==64044:
            matched.append(dict(seq=seq,receivedAt=received,handle=handle,path=path,gitBlob=blob,sha256=sha,submission=batch,sigDigest=sigdigest,entryHash=row["entryHash"],previous=prev))
    return page["head"],matched
head, rows = ledger(64042, 3)
byseq = {row["seq"]: row for row in rows if row["seq"] == 64044}
assert set(byseq) == {64044}
assert byseq[64044]["path"] == target and byseq[64044]["handle"] == "tharunekam"
assert (byseq[64044]["gitBlob"], byseq[64044]["sha256"]) == expected[target]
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

assert byseq[64044]["matches_stock_accepted_bytes"]
assert all(row["signature_verified_against_current_github_keys"] for row in batches.values())
views = {}
for label, path in (("parent",target),("rank_six",children[0]),("rank_five",children[1])):
    views[label] = {}
    for endpoint, author in (("queue",""),("pending","lefttosolve2"),("pending","tharunekam")):
        key = endpoint + ("-" + author if author else "")
        args = {"paths":path,"view":"earliest"}
        if author:
            args["by"]=author
        response = document(site+"/api/"+endpoint+"?"+urllib.parse.urlencode(args),label+"-"+key+".json")
        assert "earliest" in response, response
        views[label][key] = response["earliest"]
def git(*args):
    return subprocess.check_output(["git",*args],cwd="canonical",text=True).strip()
def tree(path):
    line=git("ls-tree","HEAD","--",path)
    if not line: return None
    mode,kind,blob,actual=line.split(maxsplit=3)
    assert mode=="100644" and kind=="blob" and actual==path
    return blob
canonical={"main":git("rev-parse","HEAD"),"paths":{path:tree(path) for path in [target,*children]}}
assert byseq[64044]["entryHash"]=="6c3bd6c7f296bc252f8f6afb66fd35819487a9bc7b484078e6c3efdd968595e9"
result={"observed":datetime.datetime.now(datetime.timezone.utc).isoformat(),"entry":byseq[64044],"envelope":batches["613be19a2578bc5b0387a10e"],"earliest":views,"canonical":canonical}
record("current.json",(json.dumps(result,indent=2)+"\n").encode())
print("W9061598_ORIGINAL_SESSION",json.dumps(result,sort_keys=True,separators=(",",":")),flush=True)
