"""Compile canonical constant bounds with the actual upstream field and ordinary Lean kernel."""
from hashlib import sha256
from pathlib import Path
import json, os, shutil, subprocess

base=Path(os.environ["GITHUB_WORKSPACE"])
src=base/"compiled-sources"
result=base/"results"
result.mkdir(exist_ok=True)
packet=Path(__file__).resolve().parent
workers=base/"evidence/research/math-fleet/workers"
items=[
    (base/"checker/statements/oeis-a401119.lean","OMAStatements/S_oeis_a401119.lean"),
    (packet/"PackedArithmetic.lean","FleetResearch/W23/A401119/PackedArithmetic.lean"),
    (workers/"w23/runs/20261204-a401119/formal/FiberScaling.lean","FleetResearch/W23/A401119/FiberScaling.lean"),
    (workers/"w23/runs/20261204-a401119/formal/Subfield.lean","FleetResearch/W23/A401119/Subfield.lean"),
    (packet/"PackedWitness.lean","PackedWitness.lean"),
    (packet/"FiniteGold.lean","FiniteGold.lean"),
    (packet/"base11/BaseEleven.lean","BaseEleven.lean")]
env=os.environ.copy()
prior=[str(Path(p).resolve()) for p in env.get("LEAN_PATH","").split(os.pathsep) if p]
env["LEAN_PATH"]=os.pathsep.join([str(src),*prior])
out=[]
for source,rel in items:
    path=src/rel
    path.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(source,path)
    command=["lean","-j1","-DautoImplicit=false","-DrelaxedAutoImplicit=false","-o",str(path.with_suffix(".olean")),str(path)]
    check=subprocess.run(command,cwd=src,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    log=check.stdout
    (result/(path.stem+".log")).write_text(log)
    # The registered input intentionally contains its open theorem. No new proof
    # may use that theorem; our exported declaration audits enforce this.
    lines=log.splitlines()
    warnings=[line for line in lines if "warning:" in line]
    if (rel == "OMAStatements/S_oeis_a401119.lean" and
        sha256(source.read_bytes()).hexdigest() == "dffcc6259e3fe8521cc8ce1879e000a329fb59ad80ce9e5128c802e2cfdc7737"):
        expected = f"{path}:33:8: warning: declaration uses `sorry`"
        warnings = [line for line in warnings if line != expected]
    passed=check.returncode==0 and "sorryAx" not in log and "error:" not in log and not warnings
    if rel in ("PackedWitness.lean","FiniteGold.lean","BaseEleven.lean"):
        audits=[x for x in log.splitlines() if "depends on axioms:" in x or "does not depend on any axioms" in x]
        passed=passed and len(audits)=={"PackedWitness.lean":1,"FiniteGold.lean":3,"BaseEleven.lean":2}[rel]
        if any("depends on axioms:" in x and
               set(x.split("[")[-1].rstrip("]").split(", "))-{"propext","Classical.choice","Quot.sound"}
               for x in audits): passed=False
    record=dict(module=rel,sha256=sha256(source.read_bytes()).hexdigest(),exit_code=check.returncode,accepted=passed)
    out.append(record)
    print(rel,record,flush=True)
    if not passed:
        print(log,flush=True)
        break
(result/"result.json").write_text(json.dumps(dict(commit=os.environ["GITHUB_SHA"],
    version=subprocess.check_output(["lean","--version"],text=True).strip(),modules=out),indent=2)+"\n")
raise SystemExit(0 if len(out)==len(items) and all(x["accepted"] for x in out) else 1)
