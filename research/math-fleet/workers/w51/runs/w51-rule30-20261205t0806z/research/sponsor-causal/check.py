"""Strict source-bound axiom audit against the sponsor's actual library and installed kernel."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

repo=Path.cwd()
out=repo/"causal-receipt"
build=out/"compiled"
build.mkdir(parents=True,exist_ok=True)
worker=repo/"research/math-fleet/workers/w51/runs/w51-rule30-20261205t0806z"
sponsor=repo/"sponsor"
sponsor_sha="86e18fa1a764f0b208cb6de174422dfcc345dfdd"
assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=sponsor,text=True).strip()==sponsor_sha
assert subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip()==os.environ["GITHUB_SHA"]
version=subprocess.check_output(["lean","--version"],text=True).strip()
assert "4.35.0" in version and "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in version
logical="lean/Ruliology/CellularAutomata/Rule30SidewaysLocks.lean"
blob=subprocess.check_output(["git","rev-parse",sponsor_sha+":"+logical],cwd=sponsor,text=True).strip()
assert blob=="ff78d3178673ea014bde51284374da35f9afe969"
installed=subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=sponsor/"lean",text=True).strip()
paths=[str(build)]+[str((sponsor/"lean"/p).resolve()) for p in installed.split(os.pathsep) if p]
env={**os.environ,"LEAN_PATH":os.pathsep.join(paths)}
allowed={"propext","Classical.choice","Quot.sound"}
receipt={"worker":os.environ["GITHUB_SHA"],"sponsor":sponsor_sha,"sponsor_module_blob":blob,"lean":version,
         "release_sha256":"7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d",
         "root_proved":False,"files":{}}
folder = worker / "research/sponsor-causal"
width = sys.argv[1]
if width == "joint":
    # Both certificate jobs used this exact source revision and compiler.
    # Check the imported binary hashes against their individual compiler receipts.
    for k in ("12","17"):
        dep = repo / ("strip-"+k)
        record = json.loads((dep / "scope.json").read_bytes())
        assert (record["worker"],record["sponsor"],record["lean"]) == (receipt["worker"],sponsor_sha,version)
        for src,checked in record["files"].items():
            assert checked["passed"]
            stem = Path(src).stem
            body = (dep / "compiled" / (stem+".olean")).read_bytes()
            assert sha256(body).hexdigest() == checked["olean_sha256"]
            target = build / (stem+".olean")
            if target.exists():
                assert target.read_bytes() == body
            else:
                target.write_bytes(body)
    targets = [worker / "research/sponsor-ge2" / (s+".lean") for s in ("W51SponsorGapCore","W51SponsorGapCoding")]
    targets += [folder / "W51SponsorJointCausal.lean"]
else:
    assert width in ("12","17")
    manifest = json.loads((folder / "manifest.json").read_bytes())[width]
    targets = [folder / "W51SponsorCausalStrip.lean"] + [repo / "generated" / (f["name"]+".lean") for f in manifest["files"]]
    if width == "17":
        targets += [folder / (s+".lean") for s in ("W51SponsorGapRigidity","W51SponsorGapDeadline","W51SponsorCodedSingleton")]
for path in targets:
    base=path.read_bytes()
    assert not re.search(rb"\b(?:sorry|admit|axiom|sorryAx|native_decide)\b",base)
    (out/(path.stem+".source.lean")).write_bytes(base)
    ns=re.findall(r"^namespace ([\w.]+)$",base.decode(),re.M)
    assert len(ns)==1
    names=[ns[0]+"."+n for n in re.findall(r"^#print axioms (\w+)$",base.decode(),re.M)]
    assert names and len(set(names))==len(names)
    prefix=base+b"\n"
    first=prefix.count(b"\n")+1
    material=prefix+"".join("#print axioms _root_."+n+"\n" for n in names).encode()
    (build/path.name).write_bytes(material)
    command=["lean","-j1","--json","-o",path.stem+".olean",path.name]
    run=subprocess.run(command,cwd=build,env=env,capture_output=True)
    (out/(path.stem+".stdout")).write_bytes(run.stdout)
    (out/(path.stem+".stderr")).write_bytes(run.stderr)
    reports={}
    diagnostics=[]
    for line in run.stdout.splitlines():
        msg=json.loads(line)
        if msg.get("severity") in ("error","warning"):
            diagnostics.append(msg)
            print(path.name,msg,flush=True)
        pos=msg.get("pos",{})
        idx=pos.get("line",0)-first
        if msg.get("severity")!="information" or pos.get("column")!=0 or not 0<=idx<len(names):
            continue
        name=names[idx]
        text=msg["data"]
        if text=="'"+name+"' does not depend on any axioms":
            axioms=[]
        else:
            hit=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text,re.S)
            assert hit and hit[1]==name,(name,text)
            axioms=[a.strip() for a in hit[2].split(",") if a.strip()]
        assert name not in reports
        reports[name]=axioms
    obj=build/(path.stem+".olean")
    passed=run.returncode==0 and not run.stderr and not diagnostics and set(reports)==set(names) and all(set(a)<=allowed for a in reports.values()) and obj.is_file() and obj.stat().st_size>0
    receipt["files"][path.name]={"command":command,"source_sha256":sha256(base).hexdigest(),"exit":run.returncode,
        "axioms":reports,"diagnostics":diagnostics,"passed":passed,"olean_sha256":sha256(obj.read_bytes()).hexdigest() if obj.exists() else None}
    (out/"scope.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(path.name,len(reports),passed,flush=True)
    if not passed:
        sys.exit(1)
