"""Reconcile the original Erickson upper H2 archive with its published stock-check evidence."""
from base64 import b64encode
from datetime import datetime, timezone
from hashlib import sha1, sha256
from io import BytesIO
import json
from pathlib import Path
import re
import sys
from urllib.parse import urlencode
from urllib.request import Request, urlopen
from zipfile import ZipFile

repo, out = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
out.mkdir(parents=True, exist_ok=True)
origin = "research/math-fleet/workers/w842/delivery/verification/original-47616324269"
audit = json.loads((repo/origin/"audit.json").read_bytes())
artifact = audit["artifact"]
assert artifact["id"] == 15980470172 and artifact["workflow_run"]["id"] == 47616324269
url = "https://nightly.link/tharunekam/math-work/actions/runs/47616324269/"+artifact["name"]+".zip"
raw = urlopen(Request(url, headers={"User-Agent":"math-work-original-artifact-replay"}),timeout=90).read()
assert len(raw)==348275 and "sha256:"+sha256(raw).hexdigest()==artifact["digest"]
(out/"original-15980470172.zip").write_bytes(raw)
encoded = b64encode(raw).decode("ascii")
print("BEGIN ORIGINAL ZIP 15980470172",len(raw),sha256(raw).hexdigest(),flush=True)
for i in range(0,len(encoded),3000):
    print("W842H2_ORIGINAL_ZIP",i//3000,encoded[i:i+3000],flush=True)
print("END ORIGINAL ZIP 15980470172",flush=True)

def digest(v):
    return sha256(v).hexdigest()

def git(v):
    return sha1(b"blob "+str(len(v)).encode()+b"\0"+v).hexdigest()

def auditzip(data):
    with ZipFile(BytesIO(data)) as z:
        assert z.testzip() is None
        names=z.namelist()
        assert len(names)==len(set(names)) and all(not p.startswith("/") and ".." not in Path(p).parts for p in names)
        entries={p:z.read(p) for p in names if not p.endswith("/")}
        manifest=entries["SHA256SUMS"]
        previous={}
        for line in manifest.decode().splitlines():
            match=re.fullmatch(r"([0-9a-f]{64})  (?:\./)?(.+)",line)
            assert match,line
            h,p=match.groups()
            assert p not in previous and digest(entries[p])==h,p
            previous[p]=h
        assert set(previous)==set(entries)-{"SHA256SUMS"}
        return entries,previous

entries,hashes=auditzip(raw)
for path in ["SHA256SUMS","uniform-verdict.json","check-results.json","inputs.json","retained-parent-verdict.json",
             "priority-queue.body","priority-queue.json","priority-desk.body","priority-desk.json",
             "priority-pending.json","uniform-checker.log","driver.log","opg-exact-colorings-of-graphs.R2.H2.R1.H2-lint.json"]:
    assert entries[path]==(repo/origin/path).read_bytes(),path
inputs=json.loads(entries["inputs.json"])
assert inputs==audit["verified_inputs"]
for path,pin in inputs["files"].items():
    s=entries["sources/"+path]
    assert len(s)==pin["bytes"] and digest(s)==pin["sha256"] and git(s)==pin["git_blob"],path
    assert (repo/"research/math-fleet/workers/w842/delivery"/path).read_bytes()==s,path
nested=[p for p in hashes if p.endswith(".zip")]
assert len(nested)==1
earlier,oldhashes=auditzip(entries[nested[0]])
assert earlier["adjacent-verdict.json"] and json.loads(earlier["adjacent-verdict.json"])["verdict"]=="accepted"
verdict=json.loads(entries["uniform-verdict.json"])
assert verdict["verdict"]=="accepted" and verdict["errors"]==[] and verdict["ok"]
assert verdict["target"]=="OMA.R_opg_exact_colorings_of_graphs_R2_H2_R1.H2" and verdict["theorem"]=="OMA.solution"
assert verdict["prerequisite"]=="reductions/opg-exact-colorings-of-graphs.R2.H2.R1.lean"
assert "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]" in verdict["log"]
assert audit["stock_verdict"]["check"]["uniform"]["exit"]==0


report={"source_run":47616324269,"original_artifact":artifact,"sha256":digest(raw),
        "all_original_members":hashes,"nested_original_members":oldhashes,"source_bindings":inputs,
        "accepted":verdict}
(out/"audit.json").write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
print("W842H2 STOCK ZIP VERIFIED",len(hashes),len(oldhashes),git(entries["uniform-verdict.json"]),flush=True)
print("BEGIN ORIGINAL STOCK VERDICT",flush=True);print(entries["uniform-verdict.json"].decode(),end="",flush=True)
print("END ORIGINAL STOCK VERDICT",flush=True)

paths=",".join(inputs["files"])
for name,address in {
    "earliest":"https://lefttosolve.com/api/queue?"+urlencode({"view":"earliest","paths":paths}),
    "publisher":"https://lefttosolve.com/api/submit",
}.items():
    info={"url":address,"checked_at":datetime.now(timezone.utc).isoformat(timespec="seconds")}
    try:
        with urlopen(Request(address,headers={"User-Agent":"math-work-original-artifact-replay"}),timeout=35) as page:
            body=page.read();info.update(status=page.status,sha256=digest(body),bytes=len(body))
        (out/(name+".body")).write_bytes(body)
        print("BEGIN PUBLIC "+name,body.decode("utf-8","replace"),"END PUBLIC "+name,sep="\n",flush=True)
    except Exception as exc:
        info.update(error=str(exc))
    (out/(name+".json")).write_text(json.dumps(info,indent=2,sort_keys=True)+"\n")
