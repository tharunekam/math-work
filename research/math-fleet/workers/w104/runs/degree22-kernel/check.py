"""Check the compact conventional-basis certificate in the pinned Lean kernel."""
import concurrent.futures, hashlib, json, os, shutil, subprocess, sys
from pathlib import Path

base=Path(os.environ["GITHUB_WORKSPACE"])
packet=Path(__file__).resolve().parent
workers=base/"evidence/research/math-fleet/workers"
sources=base/"degree22-modules"
results=base/"results"
results.mkdir(exist_ok=True)
subprocess.run([sys.executable,"-I",str(packet/"generate.py"),str(workers/"w23/runs/20261204-a401119/staged/115"),
                str(workers/"w104/runs/gold-character/formal/degree22/primitive.csv.gz"),str(sources)],check=True)
stmt=sources/"OMAStatements/S_oeis_a401119.lean"
stmt.parent.mkdir(exist_ok=True)
shutil.copyfile(base/"checker/statements/oeis-a401119.lean",stmt)
if hashlib.sha256(stmt.read_bytes()).hexdigest() != "dffcc6259e3fe8521cc8ce1879e000a329fb59ad80ce9e5128c802e2cfdc7737":
    raise ValueError("The canonical A401119 statement differs from the pinned prerequisite")
lookup=[str(Path(p).resolve()) for p in os.environ.get("LEAN_PATH","").split(os.pathsep) if p]
env=dict(os.environ)
env["LEAN_PATH"]=os.pathsep.join([str(sources),*lookup])
modules=[]
def compile_module(p):
    module=p.stem
    cmd=["lean","-j1","-DautoImplicit=false","-DrelaxedAutoImplicit=false","-o",str(p.with_suffix(".olean")),str(p)]
    proc=subprocess.run(cmd,cwd=sources,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    log=proc.stdout
    (results/(module+".log")).write_text(log)
    warnings=[s for s in log.splitlines() if "warning:" in s]
    if p == stmt:
        expected = f"{stmt}:33:8: warning: declaration uses `sorry`"
        warnings = [line for line in warnings if line != expected]
    ok=proc.returncode==0 and not warnings and not any(w in log for w in ["error:","sorryAx"])
    audits=[s for s in log.splitlines() if "depends on axioms:" in s or "does not depend on any axioms" in s]
    if module in ("Degree22Window","Audit"):
        ok=ok and len(audits)>0 and not any("depends on axioms:" in s and set(s.split("[")[-1].rstrip("]").split(", "))-{"propext","Classical.choice","Quot.sound"} for s in audits)
    r=dict(module=module,source=hashlib.sha256(p.read_bytes()).hexdigest(),exit_code=proc.returncode,accepted=ok,audits=audits)
    (results/(module+".json")).write_text(json.dumps(r,indent=2)+"\n")
    print(module,"accepted" if ok else "FAILED",flush=True)
    if not ok: print(log[-25000:],flush=True)
    return r

for p in [stmt,sources/"Degree22Foundation.lean",sources/"Degree22Window.lean"]:
    rec=compile_module(p)
    modules.append(rec)
    if not rec["accepted"]: break
if all(m["accepted"] for m in modules):
    batches=sorted(sources.glob("Degree22Batch*.lean"))
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        modules.extend(pool.map(compile_module,batches))
    if all(m["accepted"] for m in modules):
        audit=sources/"Audit.lean"
        audit.write_text("\n".join("import "+p.stem for p in batches)+"\n"+"\n".join(
            f"#print axioms MathFleet.W104.Degree22.negative{i:03d}_checked" for i in range(166))+
            "\n#print axioms MathFleet.W104.Degree22.degree22_log_collision_six\n")
        modules.append(compile_module(audit))
ok=len(modules)==12 and all(m["accepted"] for m in modules) and len(modules[-1]["audits"])==167
(results/"verification.json").write_text(json.dumps(dict(commit=os.environ["GITHUB_SHA"],
    version=subprocess.check_output(["lean","--version"],text=True).strip(),accepted=ok,modules=modules),indent=2)+"\n")
raise SystemExit(0 if ok else 1)
