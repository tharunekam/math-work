"""Verify the canonical OMA theorem from either recovered physical objects or exclusively canonical-source modules."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from io import BytesIO
import base64
import hashlib
import json
import lzma
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import threading
import time
from urllib.request import Request, urlopen
from zipfile import ZipFile

here=Path(__file__).resolve().parent
mode=sys.argv[1]
assert mode in {"physical","archived"}
work=Path("work").resolve();work.mkdir()
report=Path("report").resolve();report.mkdir()
lean=shutil.which("lean")
version=subprocess.check_output([lean,"--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
digest=lambda data:sha256(data).hexdigest()
problem="Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1"
raw=(here/(problem+".lean")).read_bytes()
src=raw.decode()
assert len(raw)==349825 and digest(raw)=="000e13369ff1656b02bd3ab11c2323ecad2fe12db0994c815451590f4e59bbb5"
old=(here.parent/"minimal147"/(problem+".lean")).read_text()
assert digest(old.encode())=="a57204fcfd6b103fc80f464c309230e68c0594e18f239dc62ae66cea96a3f6d0"
assert len(re.findall(r"\bvariables\b",old))==2 and old.count("/-!")==2
canonical_import,oldbody=old.split("\n",1)
header,body=src.split("\n",1)
assert header==canonical_import=="import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1"
assert body.startswith("\n/-!")
module_doc,body=body[1:].split("\n",1)
assert module_doc.startswith("/-!") and module_doc.endswith("-/")
assert oldbody.replace("variables : Nat) (v : Nat → Bool)","nvars : Nat) (v : Nat → Bool)").replace("seed t variables)","seed t nvars)").replace("/-!","/-")==body
assert not re.search(r"\b(?:sorry|admit|native_decide|axiom)\b",src)
assert len(re.findall(r"^def b\d+ := advance ",src,re.M))==147
assert raw.splitlines()[-2].startswith(b"theorem OMA.solution")
archive=lzma.compress(raw,preset=6)
(report/(problem+".lean")).write_bytes(raw)
(report/(problem+".lean.xz")).write_bytes(archive)
up=Path("upstream").resolve()
prereq=Path("canonical/prerequisite-receipt.json").resolve()
pre=json.loads(prereq.read_bytes())
assert all(x["exit_code"]==0 for x in pre["sources"])
assert pre["upstream_checkout"]=="08673a086d873c7356819d670227d6bc3c7516d8"
assert pre["formal_conjectures"]=="9097e2f90e66d2f6244209cb1c07f7120d17ec53"
assert pre["sources"][-1]["git_blob"]=="bbf68921225f11cb14b6ef57171b2ef4841fdd2f"
shutil.copyfile(prereq,report/"prerequisite-receipt.json")
(up/"proofs").mkdir(exist_ok=True)
(up/"proofs"/(problem+".lean")).write_bytes(raw)
lint_cmd=[sys.executable,"-I","tools/lint.py","proofs/"+problem+".lean","data/catalog.json"]
lintp=subprocess.run(lint_cmd,cwd=up,text=True,capture_output=True)
lint=json.loads(lintp.stdout)
assert lintp.returncode==0 and not lintp.stderr and lint["ok"] and lint["theorem"]=="OMA.solution" and not lint["errors"]
(report/"lint.json").write_text(json.dumps(lint,indent=2)+"\n")
opts="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 100000000 in\n"
records={}
lock=threading.Lock()
def check(name,content):
    if "/-!" not in content:
        lines=content.splitlines(keepends=True)
        n=0
        while n<len(lines) and lines[n].startswith("import "):
            n+=1
        assert n>0
        lines.insert(n,"\n/-! Canonical Erdős 107 proof component "+name+". -/\n")
        content="".join(lines)
    (work/(name+".lean")).write_text(content)
    cmd=[lean,"-j1","-DElab.async=false","-s","131072","-o",name+".olean",name+".lean"]
    t=time.monotonic()
    r=subprocess.run(["/usr/bin/time","-o",name+".resources","-f","%M %U %S"]+cmd,cwd=work,
        env=dict(os.environ,LEAN_PATH=str(work)+":"+os.environ["LEAN_PATH"]),capture_output=True,text=True)
    fields=(work/(name+".resources")).read_text().splitlines()[-1].split()
    obj=work/(name+".olean")
    res=dict(command=cmd,version=version,exit=r.returncode,elapsed_seconds=round(time.monotonic()-t,3),peak_rss_kib=int(fields[0]),
             user_seconds=float(fields[1]),system_seconds=float(fields[2]),source_sha256=digest(content.encode()),stdout=r.stdout,stderr=r.stderr,
             olean_sha256=digest(obj.read_bytes()) if obj.exists() else None)
    (report/(name+".lean")).write_text(content)
    (report/(name+".json")).write_text(json.dumps(res,indent=2)+"\n")
    with lock:
        records[name]=res
        (report/"progress.json").write_text(json.dumps(records,indent=2)+"\n")
        print("W40_CANON_MODULE "+json.dumps({name:res}),flush=True)
    assert not r.returncode and not r.stderr and not any(p in r.stdout for p in ["sorryAx","warning:","error:"]), (name,r.stdout,r.stderr)
    for a in re.findall(r"depends on axioms: \[([^\]]*)\]",r.stdout):
        assert set(a.split(", "))<={"propext","Classical.choice","Quot.sound"}
    return res

def endpoint_archive():
    repo="https://api.github.com/repos/tharunekam/math-work/actions"
    run=47478831356
    def get(path,timeout=220):
        req=Request(repo+path,headers={"User-Agent":"W40-canonical-endpoint","Accept":"application/vnd.github+json"})
        req.add_unredirected_header("Authorization","Bearer "+os.environ["GH_TOKEN"])
        with urlopen(req,timeout=timeout) as f:return f.read()
    for i in range(180):
        state=json.loads(get(f"/runs/{run}"))
        assert state["head_sha"]=="cb3d966d0bad6378b43fbbf4c9f1d7ea28e5b060"
        if state["status"]=="completed":
            assert state["conclusion"]=="success",state["conclusion"]
            break
        time.sleep(20)
    else: raise TimeoutError("Endpoint restoration did not complete")
    matches=[a for a in json.loads(get(f"/runs/{run}/artifacts?per_page=100"))["artifacts"] if a["name"]=="minimal147-certified-endpoint-objects"]
    assert len(matches)==1
    a=matches[0];data=get("/artifacts/"+str(a["id"])+"/zip")
    assert digest(data)==a["digest"][7:]=="824a3f16b1670cbb574f5505af3f79f43820aee028edf87061433110b1c81afb" and len(data)==a["size_in_bytes"]==125704157
    with ZipFile(BytesIO(data)) as zip:
        path=next(s for s in zip.namelist() if s.endswith("minimal147-endpoints.tar.zst"))
        (work/"endpoints.tar.zst").write_bytes(zip.read(path))
    subprocess.run(["tar","--zstd","-xf","endpoints.tar.zst"],cwd=work,check=True)
    manifest=json.loads((work/"object-manifest.json").read_bytes())
    for filename,e in manifest.items():
        assert digest((work/filename).read_bytes())==e["sha256"]
    oldcheck=json.loads((here.parent/"minimal147/all-147-kernel-and-terminal.json").read_bytes())["kernel"]
    for rec in oldcheck["records"]:
        assert digest((work/(rec["name"]+".olean")).read_bytes())==rec["olean_sha256"]
        assert digest((work/(rec["name"]+".lean")).read_bytes())==rec["source_sha256"]
    assert digest((work/"KernelClosure.olean").read_bytes())=="f8692a0a0cf8634e7325f35e0219f2ce2ec5683f4aac8c37a1a8bd02e765d7d3"
    assert digest((work/"Combined.olean").read_bytes())==oldcheck["combined_olean_sha256"]
    return dict(run=run,artifact=a["id"],bytes=a["size_in_bytes"],digest=a["digest"],objects=len(manifest),
                checked_olean=manifest["KernelClosure.olean"]["sha256"],board_olean=manifest["KStage140x147.olean"]["sha256"])

leaf=body.index("namespace Disjoint0x32\n")
base=check("PhysicalBase",header+"\n"+module_doc+"\n"+body[:leaf]+"\n#print axioms W40PackedBoard.seed_good\n")
actual=None
if mode=="archived":
    actual=endpoint_archive()
    endpoint="KernelClosure"
else:
    prev="PhysicalBase"
    boundaries=list(re.finditer(r"(?m)^namespace ((?:Disjoint|Joined)\d+x\d+)\n",body))
    root=body.index("namespace W40DisjointInitial\n",boundaries[-1].end())
    starts=[m.start() for m in boundaries]+[root]
    assert len(boundaries)==119 and starts[0]==leaf
    for i in range(0,119,16):
        end=min(119,i+16)
        name=f"PhysicalSeed{i:03}x{end:03}"
        check(name,"import "+prev+"\n"+body[starts[i]:starts[end]])
        prev=name
    stages=[body.index(opts+"def b"+str(i)+" :=") for i in range(1,148)]
    stage_end=body.index("end W40WaveTape",stages[-1])
    stages.append(stage_end)
    check("PhysicalCore","import "+prev+"\n"+body[root:stages[0]]+"end W40WaveTape\n#print axioms W40WaveTape.result\n")
    prev="PhysicalCore"
    for i in range(0,147,12):
        end=min(i+12,147)
        name=f"PhysicalStates{i+1:03}x{end:03}"
        check(name,"import "+prev+"\nnamespace W40WaveTape\nopen W40Joint\n"+body[stages[i]:stages[end]]+
            "end W40WaveTape\n#print axioms W40WaveTape.b"+str(end)+"\n")
        prev=name
    endpoint=prev

gate=body.index("namespace W40Joint\nopen W40PackedBoard",body.index("def b147 := advance"))
outer=body.index("namespace W40FullCover",gate)
top=body.index("theorem W40FullCover.exactTarget",outer)
closed=next(row for row in body[gate:outer].splitlines() if row.startswith("def closed := "))
assert "W40WaveTape.b147.val" in closed
gate_src=body[gate:outer]
if mode=="archived":
    assert gate_src.count(closed+"\n")==1
    gate_src=gate_src.replace(closed+"\n","")
check("ActualGate",header+"\nimport "+endpoint+"\n"+gate_src+"\n#print axioms W40Joint.geometric\n")
cover=body[outer:top]
left,after=cover.split("private theorem joinAll",1)
join,after=after.split("\n",1)
rows,tail=after.split("theorem gAll",1)
check("ActualCover","import ActualGate\n"+left+"end W40FullCover\n#print axioms W40FullCover.fast_sound\n")
starts=list(re.finditer(r"set_option maxRecDepth 16384 in\nset_option maxHeartbeats 4000000 in\ndef g(\d+) :",rows))
assert [int(x[1]) for x in starts]==list(range(15))
open_cover="namespace W40FullCover\nopen W40Coloring W40Reflection W40PairData W40FullPairs\n"
row_names=[]
chunks=[]
for i,x in enumerate(starts):
    name="ActualRows"+str(i);row_names.append(name)
    chunk=rows[x.start():(starts[i+1].start() if i+1<len(starts) else len(rows))]
    chunks.append(chunk)
    check(name,"import ActualCover\n"+open_cover+chunk+"end W40FullCover\n#print axioms W40FullCover.g"+str(i)+"\n#print axioms W40FullCover.f"+str(i)+"\n")
assert "".join(chunks)==rows
check("ActualJoined","".join("import "+n+"\n" for n in row_names)+open_cover+"private theorem joinAll"+join+
    "\ntheorem gAll"+tail+"\n#print axioms W40FullCover.cover\n")
typed,rem=body[top:].split("\n",1)
checked,solution=rem.split("theorem OMA.solution",1)
solution="theorem OMA.solution"+solution
assert solution.startswith("theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=\n  W40FullCover.exactTarget W40Joint.checked.down")
final=check("ActualCanonical",header+"\nimport ActualJoined\n"+module_doc+"\n"+typed+"\n"+(checked if mode=="physical" else "")+solution+
    "\n#print axioms OMA.solution\n")
assert "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]" in final["stdout"]
shutil.copyfile(work/"ActualCanonical.olean",report/"ActualCanonical.olean")
record=dict(mode=mode,source_sha256=digest(raw),source_bytes=len(raw),original_source_sha256=digest(old.encode()),
            xz_sha256=digest(archive),xz_bytes=len(archive),run=int(os.environ["GITHUB_RUN_ID"]),head=os.environ["GITHUB_SHA"],
            version=version,original_import=header,physical_base=base,authenticated_endpoints=actual,prerequisite_sha256=digest(prereq.read_bytes()),
            reduction_git_blob=pre["sources"][-1]["git_blob"],physical_stages=147,physical_rows=35161,worlds=17329,finite_outer_decision_groups=15,
            finite_outer_source_sha256=digest(cover.encode()),exact_final_source=solution,final=final,modular_kernel=True,official_single_file_verdict=False)
(report/"canonical.json").write_text(json.dumps(record,indent=2)+"\n")
print("W40_MIN147_CANONICAL_FINAL "+json.dumps(record,separators=(",",":")),flush=True)
