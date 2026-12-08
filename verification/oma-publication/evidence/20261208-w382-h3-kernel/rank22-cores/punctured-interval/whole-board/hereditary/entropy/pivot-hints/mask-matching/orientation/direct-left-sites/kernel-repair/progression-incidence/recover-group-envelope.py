"""Recover and authenticate actual first-party entries for the original four-file handoff."""
import base64,hashlib,json,pathlib,re,subprocess,urllib.request,urllib.parse
out=pathlib.Path("w406-public");prior=json.loads((out/"readback.json").read_bytes())
rows={r["path"]:r for r in prior["original_four"]}
def get(url,name):
    with urllib.request.urlopen(urllib.request.Request(url,headers={"User-Agent":"original-math-work-publisher-receipt-verification/1"}),timeout=35) as response: raw=response.read()
    (out/name).write_bytes(raw);return raw
batches={};ledger=[]
for path,earliest in prior["public"]["signed"]["earliest"].items():
    if path not in rows:continue
    seq=earliest["seq"];pub=json.loads(get("https://lefttosolve.com/api/receipts?"+urllib.parse.urlencode({"after":seq-1,"limit":1}),"ledger-"+str(seq)+".json"))
    row,=pub["receipts"];line=row["line"]
    assert row["seq"]==seq and hashlib.sha256(line.encode()).hexdigest()==row["entryHash"]
    version,n,stamp,who,file,blob,sha,bid,sig,prev=line.split()
    assert version=="r1" and int(n)==seq and path==file and who==earliest["handle"]
    assert re.fullmatch(r"[0-9a-f]+",bid)
    if bid not in batches:
        env=json.loads(get("https://lefttosolve.com/api/submissions/"+bid,"batch-"+bid+".json"))
        assert env["id"]==bid and env["handle"]==who and re.fullmatch(r"[A-Za-z0-9-]+",who)
        armor=env["signature"].encode()
        digest=hashlib.sha256(base64.b64decode(b"".join(armor.strip().splitlines()[1:-1]),validate=True)).hexdigest();assert sig==digest
        signature=out/(bid+".sig");signature.write_bytes(armor)
        public=get("https://github.com/"+who+".keys",bid+".keys")
        keys=out/(bid+".allowed");keys.write_text("".join(who+" "+line+"\n" for line in public.decode().splitlines() if line.strip()))
        verify=subprocess.run(["ssh-keygen","-Y","verify","-f",str(keys),"-I",who,"-n","lefttosolve-submit","-s",str(signature)],input=env["manifest"].encode(),stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        assert verify.returncode==0,verify.stdout
        batches[bid]={"id":bid,"handle":who,"signature_digest":digest,"verification":verify.stdout.decode().strip(),"manifest":env["manifest"],"signature":env["signature"],"receipts":env["receipts"]}
    b=batches[bid];assert b["signature_digest"]==sig and "file "+path+" "+blob+" "+sha in b["manifest"].splitlines()
    match=next(r for r in b["receipts"] if r["seq"]==seq)
    assert match["path"]==path and match["gitBlob"]==blob and match["entryHash"]==row["entryHash"]
    ledger.append({"path":path,"seq":seq,"entry_hash":row["entryHash"],"blob":blob,"sha256":sha,"handle":who,"batch":bid,"exact_original":who=="tharunekam" and blob==rows[path]["blob"] and sha==rows[path]["sha256"]})
result={"observed":prior["observed"],"signed":ledger,"batches":batches}
(out/"authenticated.json").write_text(json.dumps(result,indent=2)+"\n")
print("W406_SIGNED_PROVENANCE",json.dumps(result,separators=(",",":")),flush=True)
