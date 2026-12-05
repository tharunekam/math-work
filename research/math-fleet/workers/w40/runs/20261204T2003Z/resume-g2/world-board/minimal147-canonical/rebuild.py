"""Kernel-check the exact 147 physical transition declarations and terminal conflict."""
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
from urllib.request import Request,urlopen
from zipfile import ZipFile
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"minimal147"))
from verify import ARCHIVE_ID, ARCHIVE_SHA, ORIGINAL_RUN, COMMON_OBJECT, ROOT_OBJECT, fetch, digest

stage=Path("full").resolve();stage.mkdir()
lean=str(Path(sys.argv[1]).resolve())
version=subprocess.check_output([lean,"--version"],text=True).strip()
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
run=47476421430
pinned_head="b94f180dc339d4c63eefeb0a23b3000cfc2c2b56"
base="https://api.github.com/repos/tharunekam/math-work/actions"
def get(path):
    req=Request(base+path,headers={"User-Agent":"W40-minimal147-kernel","Accept":"application/vnd.github+json"})
    req.add_unredirected_header("Authorization","Bearer "+os.environ["GH_TOKEN"])
    return urlopen(req,timeout=150).read()
arts={a["name"]:a for a in json.loads(get(f"/runs/{run}/artifacts?per_page=100"))["artifacts"]}
pins={"minimal147-physical-source":"954bb7c813893314118a0abb26d36203a35697081977f580aacceb2b4561ff56","minimal147-ranks-and-prefix":"98a52bd2a68965bbc49c96649d813d88ecd653c1b3e05946962a87cb01c4c46f","minimal147-all-kernel-transitions":"44617d1a2268e05f1fcb104a789bcb8991ab91423d89e7ad41e97f21a7eb3db5"}
def opened(name):
    a=arts[name]
    assert a["workflow_run"]["id"]==run and a["workflow_run"]["head_sha"]==pinned_head
    raw=get("/artifacts/"+str(a["id"])+"/zip")
    assert digest(raw)==a["digest"][7:]==pins[name] and len(raw)==a["size_in_bytes"]
    return ZipFile(BytesIO(raw))
problem="Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1"
with opened("minimal147-physical-source") as z:
    src=z.read(problem+".lean").decode()
    source=json.loads(z.read(problem+".json"))
    assert digest(src.encode())==source["source_sha256"] and source["stages"]==147 and source["visits"]==35161
    assert source["rank_text_sha256"]=="915f89002b82437435cccf451de81d9bfe757b16896cc72b395b7102903d0645"
meta=json.loads(fetch(""))
assert meta["digest"]=="sha256:"+ARCHIVE_SHA and meta["workflow_run"]["id"]==ORIGINAL_RUN
raw=fetch("/zip")
assert digest(raw)==ARCHIVE_SHA and len(raw)==meta["size_in_bytes"]
with ZipFile(BytesIO(raw)) as z:
    for name in z.namelist():
        n=Path(name).name
        if n.endswith(".olean"):
            assert re.fullmatch(r"[A-Za-z0-9_]+\.olean",n) and not (stage/n).exists()
            (stage/n).write_bytes(z.read(name))
assert digest((stage/"Common.olean").read_bytes())==COMMON_OBJECT and digest((stage/"Joined0x1899.olean").read_bytes())==ROOT_OBJECT
with opened("minimal147-ranks-and-prefix") as z:
    for name in ["DisjointInitial.olean","Combined.olean","Combined.lean","verified-ranks.json"]:
        (stage/name).write_bytes(z.read(name))
rank_check=json.loads((stage/"verified-ranks.json").read_bytes())
assert rank_check["piece_count"]==147 and rank_check["candidate_sha256"]==source["source_sha256"] and rank_check["rank_visits"]==35161
opts="set_option maxRecDepth 100000 in\nset_option maxHeartbeats 100000000 in\n"
offsets=[src.index(opts+"def b"+str(i)+" :=") for i in range(1,148)]
offsets.append(src.index("end W40WaveTape",offsets[-1]))
code=[src[offsets[i]:offsets[i+1]] for i in range(147)]
assert all(block in (stage/"Combined.lean").read_text() for block in code[:3])
env=dict(os.environ,LEAN_PATH=str(stage))
records=[]
def verify(name,body):
    target=stage/(name+".lean");target.write_text(body)
    cmd=[lean,"-j1","-DElab.async=false","-s","131072","-o",name+".olean",name+".lean"]
    t=time.monotonic()
    p=subprocess.run(["/usr/bin/time","-o",name+".resources","-f","%M %U %S"]+cmd,cwd=stage,env=env,capture_output=True,text=True)
    cost=(stage/(name+".resources")).read_text().splitlines()[-1].split()
    o=stage/(name+".olean")
    rec=dict(name=name,command=cmd,exit=p.returncode,seconds=round(time.monotonic()-t,3),peak_rss_kib=int(cost[0]),
             user_seconds=float(cost[1]),system_seconds=float(cost[2]),stdout=p.stdout,stderr=p.stderr,
             source_sha256=digest(target.read_bytes()),olean_sha256=digest(o.read_bytes()) if o.exists() else None)
    records.append(rec);(stage/"progress.json").write_text(json.dumps(records,indent=2)+"\n")
    print("W40_147_PHASE "+json.dumps(rec),flush=True)
    if rec["exit"] or p.stderr or "warning:" in p.stdout or "sorryAx" in p.stdout:
        raise ValueError("failed "+name)
old="Combined"
for start in range(3,147,8):
    end=min(147,start+8)
    name=f"KStage{start+1:03}x{end:03}"
    verify(name,"import "+old+"\nnamespace W40WaveTape\nopen W40Joint\n"+"".join(code[start:end])+
           "end W40WaveTape\n#print axioms W40WaveTape.b"+str(end)+"\n")
    old=name
closed=next(l for l in src.splitlines() if l.startswith("def closed := (conflicts W40WaveTape.b147"))
verified=src[src.index("namespace W40Joint\n"+opts+"def checked"):src.index("theorem OMA.solution")]
verify("KernelClosure","import "+old+"\nnamespace W40Joint\nopen W40PackedBoard\n"+closed+"\nend W40Joint\n"+verified+"#print axioms W40Joint.checked\n")
assert "W40Joint.checked" in records[-1]["stdout"]
result=dict(source=source,run=run,head=os.environ["GITHUB_SHA"],version=version,physical_stages=147,
            kernel_prefix_stages=3,linked_stages=144,terminal_closed_worlds=17329,records=records,
            rank_check_piece_count=rank_check["piece_count"],balanced_seed_source=ARCHIVE_ID,
            checked_source_archive_id=arts["minimal147-physical-source"]["id"],prefix_archive_id=arts["minimal147-ranks-and-prefix"]["id"],
            combined_olean_sha256=digest((stage/"Combined.olean").read_bytes()),official_single_file_verdict=False)
(stage/"completed.json").write_text(json.dumps(result,indent=2)+"\n")
print("W40_147_TERMINAL "+json.dumps(result,separators=(",",":")),flush=True)

prior_path=Path(__file__).resolve().parent.parent/"minimal147/all-147-kernel-and-terminal.json"
prior=json.loads(prior_path.read_bytes())["kernel"]
assert prior["combined_olean_sha256"]==digest((stage/"Combined.olean").read_bytes())
assert [r["name"] for r in prior["records"]]==[r["name"] for r in records]
with opened("minimal147-all-kernel-transitions") as original:
    for before,after in zip(prior["records"],records):
        name=before["name"]
        assert before["source_sha256"]==after["source_sha256"] and before["olean_sha256"]==after["olean_sha256"], name
        assert original.read(name+".lean")==(stage/(name+".lean")).read_bytes(), name
    assert original.read("KernelClosure.olean")==(stage/"KernelClosure.olean").read_bytes()
manifest={p.name:{"sha256":digest(p.read_bytes()),"bytes":p.stat().st_size} for p in sorted(stage.glob("*.olean"))}
(stage/"object-manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")
report=dict(artifact_pin=pins["minimal147-all-kernel-transitions"],previous_run=run,run=int(os.environ["GITHUB_RUN_ID"]),
            root_olean=manifest["KernelClosure.olean"],last_board=manifest["KStage140x147.olean"],
            exact_prior_objects=len(prior["records"]),total_objects=len(manifest),head=os.environ["GITHUB_SHA"])
(stage/"reproduction.json").write_text(json.dumps(report,indent=2)+"\n")
print("W40_REPRODUCED_ENDPOINTS "+json.dumps(report),flush=True)
