"""Strict source-bound axiom audit against the sponsor's actual library and installed kernel."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

repo=Path.cwd()
out=repo/"ge2-receipt"
build=out/"compiled"
build.mkdir(parents=True,exist_ok=True)
worker=repo/"research/math-fleet/workers/w51/runs/w51-rule30-20261205t0806z"
sponsor=repo/"sponsor"
sponsor_sha="86e18fa1a764f0b208cb6de174422dfcc345dfdd"
assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=sponsor,text=True).strip()==sponsor_sha
assert subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip()==os.environ["GITHUB_SHA"]
version=subprocess.check_output(["lean","--version"],text=True).strip()
assert "4.35.0" in version and "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in version
logical="lean/Ruliology/CellularAutomata/Rule30PeriodTwoWidth13.lean"
blob=subprocess.check_output(["git","rev-parse",sponsor_sha+":"+logical],cwd=sponsor,text=True).strip()
assert blob=="af9aee4b2aa13a4107480a1a2706ad10dc4d209d"
installed=subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=sponsor/"lean",text=True).strip()
paths=[str(build)]+[str((sponsor/"lean"/p).resolve()) for p in installed.split(os.pathsep) if p]
env={**os.environ,"LEAN_PATH":os.pathsep.join(paths)}
allowed={"propext","Classical.choice","Quot.sound"}
receipt={"worker":os.environ["GITHUB_SHA"],"sponsor":sponsor_sha,"sponsor_module_blob":blob,"lean":version,
         "release_sha256":"7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d",
         "root_proved":False,"files":{}}
folder = worker / "research/sponsor-ge2"
if sys.argv[1:] == []:
    targets = [worker / "candidate/seven-history/W51FinitePopulation.lean",
               folder / "W51SponsorGE2.lean", folder / "W51SponsorGapCore.lean"]
elif sys.argv[1:] == ["refinements"]:
    previous = json.loads((out / "scope.json").read_bytes())
    assert {k:v for k,v in previous.items() if k != "files"} == {k:v for k,v in receipt.items() if k != "files"}
    receipt = previous
    core = receipt["files"]["W51SponsorGapCore.lean"]
    assert core["passed"]
    assert sha256((build/"W51SponsorGapCore.olean").read_bytes()).hexdigest() == core["olean_sha256"]
    reference_blobs = {"Rule30PeriodTwoGE6Exclusions":"7909ccd905488c011f1261d9c69ee0833bfe2678","Rule30PeriodTwoPure35Exclusions":"617a5b575d0852ee5e6992b7cca3919496c68035"}
    for module, expected in reference_blobs.items():
        path = "lean/Ruliology/CellularAutomata/" + module + ".lean"
        assert subprocess.check_output(["git","rev-parse",sponsor_sha+":"+path],cwd=sponsor,text=True).strip() == expected
    receipt["refinement_module_blobs"] = reference_blobs
    targets = [folder / "W51SponsorGapCoding.lean", folder / "W51SponsorGuardedWords.lean"]
else:
    raise ValueError("unknown checking stage")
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
