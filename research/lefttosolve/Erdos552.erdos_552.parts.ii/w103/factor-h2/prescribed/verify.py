"""Check the general factor theorems against the mathematical content of official W103 H1."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

here = Path(__file__).resolve().parent
source = here.parent.parent / "official/proofs/Erdos552.erdos_552.parts.ii.R2.H2.R1.H2.R1.H1.lean"
original = source.read_bytes()
assert sha256(original).hexdigest() == "85cdd9c1be8d9f0d3ae6a8d46707b74de9517d3de35362007d2fee42abdf5a07"
first = b"import OMAReductions.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1\n"
last = b"theorem OMA.solution : OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1.H1 := Ramsey552.GraphRegular.scheduled\n"
assert original.startswith(first) and original.endswith(last)
engine = original[len(first):-len(last)]
assert engine.startswith(b"import Mathlib\n") and b"OMA." not in engine and b"OMAReductions" not in engine
target = (here / "BoundedFactors.lean").read_bytes()
assert not re.search(rb"\b(?:sorry|admit|axiom)\b", engine + target)
result = Path(os.environ["RESULT"]).resolve()
build = Path(os.environ["BUILD"]).resolve()
build.mkdir(parents=True, exist_ok=False)
project = Path.cwd()
exe = subprocess.check_output(["elan","which","lean"],text=True).strip()
paths = subprocess.check_output(["lake","env","printenv","LEAN_PATH"],text=True).strip().split(os.pathsep)
env = {**os.environ,"LEAN_PATH":os.pathsep.join([str(build),*(str((project/p).resolve()) for p in paths if p)])}
names = ["Ramsey552.BoundedFactors."+x for x in ("prescribed","eventual_prescribed","near_minimum")]
audit = ("import BoundedFactors\n" + "".join("#print axioms "+x+"\n" for x in names)).encode()
report = {"registered_source_sha256":sha256(original).hexdigest(),"modules":[]}
for name, data in (("FactorEngine",engine),("BoundedFactors",target),("Reimport",audit)):
    src = build / (name+".lean")
    src.write_bytes(data)
    args = [exe,"-j1"]
    if name != "Reimport":
        args += ["-o",name+".olean"]
    args.append(src.name)
    proc = subprocess.run(args,cwd=build,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (result/(name+".log")).write_bytes(proc.stdout)
    log = proc.stdout.decode(errors="replace")
    reports = {x:sorted(a.strip() for a in ax.split(",")) for x,ax in
               re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log)}
    passed = proc.returncode == 0 and not re.search(r"\bsorryAx\b|declaration uses 'sorry'|: error:",log)
    passed = passed and all(set(ax)<={"propext","Classical.choice","Quot.sound"} for ax in reports.values())
    if name != "FactorEngine":
        passed = passed and set(names) <= reports.keys()
    if name != "Reimport":
        obj = build/(name+".olean")
        passed = passed and obj.exists() and obj.stat().st_size > 0
    report["modules"].append({"module":name,"source_sha256":sha256(data).hexdigest(),"argv":["lean",*args[1:]],
                              "exit":proc.returncode,"axiom_reports":reports,"style_warnings":log.count("warning:"),
                              "passed":bool(passed)})
    (result/"verification.json").write_text(json.dumps(report,indent=2)+"\n")
    if not passed:
        print(log,flush=True)
        raise SystemExit(1)
