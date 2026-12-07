"""Join original front and half-classification artifacts, then check the exact capacity profile."""
from pathlib import Path
from hashlib import sha256
import json
import os
import re
import shutil
import subprocess
import zipfile

root=Path(__file__).resolve().parent
build=Path(os.environ["RUNNER_TEMP"])/"four-front-profile"
build.mkdir(exist_ok=True)
receipt=root/"receipt"
receipt.mkdir(exist_ok=True)
source_roots=[root.parent/"fronts",root.parent/"kernel",root.parents[1]/"sparse-midpoint",root.parents[1]/"midpoint-three"/"lean"]
lookup={p.stem:p for folder in source_roots for p in folder.glob("*.lean")}
version=subprocess.check_output(["lean","--version"],text=True).strip()
assert "version 4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
assets=json.loads((root/"parent-receipts.json").read_bytes())
assert set(assets)=={"classification","fronts"}
digest=lambda b:sha256(b).hexdigest()
parents={}
for kind,name in [("classification","FourMidpointRank22"),("fronts","FrontReachability")]:
    row=assets[kind]
    zipped=Path(os.environ["RUNNER_TEMP"])/(kind+".zip")
    with zipped.open("wb") as sink:
        subprocess.run(["gh","api","repos/tharunekam/math-work/actions/artifacts/"+str(row["id"])+"/zip"],stdout=sink,check=True)
    assert digest(zipped.read_bytes())==row["sha256"]
    with zipfile.ZipFile(zipped) as z:
        assert z.testzip() is None
        indexes=[p for p in z.namelist() if p.endswith("receipt/index.json")]
        assert len(indexes)==1
        index=json.loads(z.read(indexes[0]))
        assert index["version"]==version and index["worker"]==row["worker"] and str(index["run"])==str(row["run"])
        assert name in index["modules"]
        compiled={}
        for entry in z.namelist():
            if entry.endswith(".olean"):
                key=Path(entry).stem
                assert key not in compiled
                compiled[key]=entry
        for key,meta in index["modules"].items():
            assert key in compiled and meta["exit_status"]==0
            assert digest(lookup[key].read_bytes())==meta["source_sha256"]
            payload=z.read(compiled[key])
            assert digest(payload)==meta["olean_sha256"]
            destination=build/(key+".olean")
            if destination.exists():assert destination.read_bytes()==payload
            destination.write_bytes(payload)
        parents[kind]={"run":row["run"],"archive":row["id"],"sha256":row["sha256"],"module":name,
                      "source_sha256":index["modules"][name]["source_sha256"]}
source=root/"FourFrontCapacity.lean"
shutil.copyfile(source,build/source.name)
cmd=["lean","-j1","-DwarningAsError=true","-o","FourFrontCapacity.olean",source.name]
proc=subprocess.run(cmd,cwd=build,env=dict(os.environ,LEAN_PATH=str(build)),stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
(receipt/"stdout.log").write_bytes(proc.stdout)
text=proc.stdout.decode()
print(text,flush=True)
assert proc.returncode==0 and not re.search(r"(?m)\b(error|warning):|sorryAx",text)
axioms={}
for match in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text):
    axioms[match[1]]=[a.strip() for a in (match[2] or "").split(",") if a.strip()]
    assert set(axioms[match[1]])<={"propext","Classical.choice","Quot.sound"}
assert {n.rsplit(".",1)[-1] for n in axioms}=={"exact_front_capacity","capacity_histogram"}
record={"command":cmd,"exit_status":proc.returncode,"version":version,"worker":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"sources":parents,"source_sha256":digest(source.read_bytes()),"olean_sha256":digest((build/"FourFrontCapacity.olean").read_bytes()),"stdout_sha256":digest(proc.stdout),"axioms":axioms}
(receipt/"index.json").write_text(json.dumps(record,indent=2)+"\n")
