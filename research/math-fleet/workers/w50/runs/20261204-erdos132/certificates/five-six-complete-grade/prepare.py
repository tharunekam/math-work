"""Verify the numerical parent's authority and import only its exact, signed modules."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

root = Path.cwd()
packet = root / "evidence" / os.environ["PKT"]
suite = json.loads((packet / "sources.json").read_text())
spec = json.loads((root / "numeric" / "receipt.json").read_text())
assert spec["run"] == "47909509852" and spec["passed"] is True
assert spec["source_commit"] == "ea4686d03c68e858a7cf819bf42fca9e0364dc5c"
assert spec["workflow_commit"] == "d25320712a842bb063c8dee3652e11e709a033e0"
version = subprocess.check_output(["lean","--version"], text=True).strip()
assert version == spec["compiler"] and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
names = ["FiveSeedKeys","FiveSignedCore","FiveRootCore"] + [f"FiveSigned{i:02d}" for i in range(17)] + [f"FiveRootPage{i:02d}" for i in range(24)] + ["FiveSignedBank","FiveRootBank"]
supplied={r["module"]:r for r in spec["modules"]}
assert len(supplied)==48 and set(supplied)==set(names)|{"ReflectedGramCore","ReflectedSparseCore"}
shared=root/"canonicalShared"
shared.mkdir()
rows=[]
arch=[]
for name in names:
    original=supplied[name]
    assert original["exit_status"]==0 and original["passed"] is True
    src = root / "numeric/objects" / (name+".lean")
    obj = root / "numeric/objects" / (name+".olean")
    log = root / "numeric/logs" / (name+".log")
    digest=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
    assert digest(src)==original["source_sha256"] and digest(obj)==original["olean_sha256"]
    assert digest(log)==original["stdout_sha256"]
    code=src.read_text()
    audited=re.findall(r"^#print axioms (\S+)",code,re.M)
    assert {n.rsplit(".",1)[-1] for n in audited}==set(original["audits"])
    assert all(set(a)<= {"propext","Classical.choice","Quot.sound"} for a in original["audits"].values())
    for f in (src,obj,log):shutil.copyfile(f,shared/f.name)
    rows.append(dict(name=name,commit=spec["source_commit"],path="research/math-fleet/workers/w50/runs/20261204-erdos132/certificates/six-colour/lower-five/lean/"+name+".lean",
        sha256=digest(src),imports=re.findall(r"^import (\S+)",code,re.M),audit=[n.rsplit(".",1)[-1] for n in audited],stage="prerequisite"))
    arch.append(dict(name=name,sha256=digest(src),lean_version=version,exit_code=0,axioms=original["audits"],command=original["command"]))
(shared/"receipts.json").write_text(json.dumps(arch,indent=2)+"\n")
(packet/"inputs.json").write_text(json.dumps(suite["base"]+rows+suite["new"],indent=2)+"\n")
