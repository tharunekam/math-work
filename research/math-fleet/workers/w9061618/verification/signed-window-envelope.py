"""Validate the original signed Erdős 39 receipt, envelope, signer, and current upstream state."""
import base64, concurrent.futures, datetime, hashlib, json, os, pathlib, re, subprocess, time
import urllib.error, urllib.parse, urllib.request

site="https://lefttosolve.com"
api="https://api.github.com"
repo="lefttosolve2/open-math-agents"
out=pathlib.Path("window-signed")
out.mkdir(exist_ok=True)
R="reductions/Erdos39.erdos_39.R3.H2.R1.lean"
H="proofs/Erdos39.erdos_39.R3.H2.R1.H1.lean"
P="proofs/Erdos39.erdos_39.R3.H2.lean"
targets={R,H,P}
expected={R:("f47e2fa5308ab55aaef2ac93dd5d8082a5084ad2","97c85deea691e75d70e6331f25efdcfed704c14a46641d89c282a5ce3077e05b"),H:("39e5080c2fb172036013fdb6fe691043113bc82f","1037a89ed618517957555ac54e3dc4cc1c548c6c6ed07aeccf9ffeb842455de2")}
def get(url, accept="application/json"):
    headers={"Accept":accept,"User-Agent":"open-math-agents-erdos39-original-signed-accounting/1"}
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
        if path in targets or seq==65606:
            matched.append(dict(seq=seq,receivedAt=received,handle=handle,path=path,gitBlob=blob,sha256=sha,submission=batch,sigDigest=sigdigest,entryHash=row["entryHash"],previous=prev))
    return page["head"],matched
head,matches=ledger(65000,1000)
byseq={v["seq"]:v for v in matches}
assert byseq[65606]["path"]==H
hseq=head["seq"] if isinstance(head,dict) else int(head)
if hseq>66000:
    for after in range(66000,hseq,1000):
        _,rows=ledger(after,1000)
        byseq.update({r["seq"]:r for r in rows})
query=urllib.parse.urlencode({"paths":",".join(sorted(targets)),"view":"earliest"})
views={}
for endpoint in ["queue","pending"]:
    for owner in ([""] if endpoint=="queue" else ["lefttosolve2","tharunekam"]):
        key=endpoint+("-"+owner if owner else "")
        try:
            views[key]=document(site+"/api/"+endpoint+"?"+query+("&by="+owner if owner else ""),key+".json")
        except Exception as exc:
            views[key]={"error":repr(exc)}
def findseq(x):
    if isinstance(x,dict):
        return ([x["seq"]] if isinstance(x.get("seq"),int) else [])+sum((findseq(v) for v in x.values()),[])
    if isinstance(x,list): return sum((findseq(v) for v in x),[])
    return []
for seq in sorted(set(findseq(views.get("queue",{}).get("earliest",{})))):
    if seq not in byseq:
        _,rows=ledger(max(0,seq-2),3)
        byseq.update({r["seq"]:r for r in rows})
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
# Include the current official GitHub state for all actual matching pull requests.
heads=["batch/w9061618-erdos39-finite-window-compactness","batch/w9061618-erdos39-verified-pair-7656699","batch/w9061618-erdos39-checkpoint-reduction"]
github={"heads":{},"matching_pulls":[],"errors":[]}
numbers=set()
for name in heads:
    try:
        q=urllib.parse.urlencode({"state":"all","head":"tharunekam:"+name})
        prs=gh("/repos/"+repo+"/pulls?"+q)
        github["heads"][name]=[x["number"] for x in prs];numbers.update(github["heads"][name])
    except Exception as exc: github["errors"].append(repr(exc))
try:
    q=urllib.parse.urlencode({"q":f'repo:{repo} is:pr "Erdos39.erdos_39.R3.H2.R1"',"per_page":50})
    issues=gh("/search/issues?"+q);numbers.update(z["number"] for z in issues["items"])
    main=gh("/repos/"+repo+"/git/ref/heads/main")
    github["main"]=main["object"]["sha"]
except Exception as exc: github["errors"].append(repr(exc))
for num in sorted(numbers):
    try:
        path=f"/repos/{repo}/pulls/{num}"
        pr=gh(path);files=gh(path+"/files?per_page=100")
        hits=[{"path":f["filename"],"blob":f["sha"]} for f in files if f["filename"] in targets]
        if hits:
            github["matching_pulls"].append({"number":num,"state":pr["state"],"merged_at":pr["merged_at"],"head":pr["head"]["sha"],"base":pr["base"]["sha"],"files":hits,"url":pr["html_url"],"title":pr["title"],"body":pr["body"]})
    except Exception as exc: github["errors"].append(repr(exc))
result={"observed":datetime.datetime.now(datetime.timezone.utc).isoformat(),"ledger_head":head,"first_scanned_after":65000,"records":list(byseq.values()),"batches":batches,"earliest":{k:v.get("earliest",v) for k,v in views.items()},"upstream":github}
record("summary.json",(json.dumps(result,indent=2)+"\n").encode())
compact={**result,"batches":{k:{**v,"all_manifest_paths":v["all_manifest_paths"][:60]} for k,v in batches.items()},"upstream":{**github,"matching_pulls":[{k:v for k,v in pr.items() if k!="body"} for pr in github["matching_pulls"]]}}
print("E39_SIGNED_ENVELOPE "+json.dumps(compact,sort_keys=True,separators=(",",":")))
for fn in sorted(out.iterdir()):
    if fn.name.startswith("ledger-after-"): continue
    raw=fn.read_bytes(); info={"file":fn.name,"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}
    print("E39_SIGNED_FILE "+json.dumps(info,separators=(",",":")))
    for i in range(0,len(raw),3000):
        print("E39_SIGNED_CHUNK "+json.dumps({"file":fn.name,"offset":i,"data":base64.b64encode(raw[i:i+3000]).decode()},separators=(",",":")))
