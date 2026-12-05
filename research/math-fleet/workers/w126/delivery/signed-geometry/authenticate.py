"""Bind the seven newly observed signed paths to their actual official source digests."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import time
from urllib.request import Request, urlopen

BASE="https://lefttosolve.com"
ROOT=Path(__file__).resolve().parent
OUT=Path("evidence-out")
OUT.mkdir(exist_ok=True)
def fetch(url):
    for attempt in range(4):
        try:
            with urlopen(Request(url,headers={"User-Agent":"math-fleet-receipt-audit/1"}),timeout=40) as response:
                return response.read()
        except OSError:
            if attempt==3: raise
            time.sleep(2**attempt)
def save_json(path,obj):
    path.write_text(json.dumps(obj,indent=2,sort_keys=True)+"\n")
keys=fetch("https://github.com/tharunekam.keys").decode().splitlines()
signers=OUT/"allowed-signers"
signers.write_text("".join("tharunekam "+k+"\n" for k in keys if k.startswith(("ssh-","ecdsa-","sk-"))))
seen={}
summary=[]
for want in json.loads((ROOT/"expected.json").read_text()):
    n=want["seq"]
    public=json.loads(fetch(f"{BASE}/r/{n}"))
    assert (public["seq"],public["path"],public["handle"])==(n,want["path"],"tharunekam")
    link=public["submission"]
    assert re.fullmatch(r"/api/submissions/[0-9a-f]{24}",link)
    ident=link.split("/")[-1]
    if ident not in seen:
        raw=fetch(BASE+link)
        record=json.loads(raw)
        assert record["id"]==ident and record["handle"]=="tharunekam"
        manifest=record["manifest"].encode()
        scope=OUT/ident;scope.mkdir(exist_ok=True)
        (scope/"manifest").write_bytes(manifest)
        (scope/"signature").write_text(record["signature"])
        check=subprocess.run(["ssh-keygen","-Y","verify","-f",str(signers),"-I","tharunekam","-n","lefttosolve-submit",
                              "-s",str(scope/"signature")],input=manifest,capture_output=True,check=True)
        evidence=(check.stdout+check.stderr).decode().strip()
        assert "SHA256:BPZ5tShDqMW9LvLWz0IW851Kb0ov3jOdU8JFh5Et+Mc" in evidence
        (scope/"verification.txt").write_text(evidence+"\n")
        (scope/"public-submission.json").write_bytes(raw)
        seen[ident]=record,sha256(manifest).hexdigest()
    record,digest=seen[ident]
    rows=[v for v in record["receipts"] if v.get("seq")==n or v.get("path")==want["path"]]
    assert len(rows)==1 and all(rows[0].get(k)==v for k,v in want.items())
    assert rows[0]["submission"]==ident and rows[0]["handle"]=="tharunekam"
    expected=f"file {want['path']} {want['gitBlob']} {want['sha256']}"
    assert [z for z in record["manifest"].splitlines() if z.startswith("file "+want["path"]+" ")]==[expected]
    save_json(OUT/f"r-{n}.json",public)
    summary.append(dict(**want,submission=ident,manifest_sha256=digest,
                        state=rows[0].get("state",public.get("state")),
                        landed=rows[0].get("landed",public.get("landed")),
                        reason=rows[0].get("reason",public.get("reason"))))
save_json(OUT/"verified.json",summary)
print(json.dumps(summary))
