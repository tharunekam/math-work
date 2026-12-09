"""Replay the original repeated-41 arithmetic, new certificates, and structural lower bound."""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
import os
import shutil
import subprocess
import sys
import time

modules = [
    "Repeated41TailOddMultiplier", "Repeated41TailRows", "Repeated41TailPratt",
    "Repeated41TailPrattData", "Repeated41Tail1523", "Repeated41TailAurifeuille",
    "Repeated41TailDivisorClasses", "Repeated41Tail1913Cover", "Repeated41Tail1913Lucas",
    "Repeated41Tail1913Certificates",
    *("Repeated41Tail1913Group" + str(i) for i in range(1, 8)),
    "Repeated41Tail1913Primes", "Repeated41Tail1913ClosedLucas",
    "Repeated41Tail1913Structure", "Repeated41Tail1913Classes", "Repeated41Tail1913Data",
    "Repeated41Tail1913", "Repeated41Tail1913Original", "Repeated41Tail1913StructuralBounds",
    "Repeated41TailNext9570", "Repeated41TailNextBounds9570"
]
source, out = (Path(p).resolve() for p in sys.argv[1:3])
if out.exists() and any(out.iterdir()):
    raise SystemExit("Use an empty replay directory")
out.mkdir(parents=True, exist_ok=True)
lean = shutil.which("lean")
checker = shutil.which("leanchecker")
version = subprocess.check_output([lean, "--version"], text=True).strip()
assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
env = dict(os.environ, LEAN_PATH=str(out), LEAN_NUM_THREADS="1", MALLOC_ARENA_MAX="1")
manifest = {"session":"sess-20261208-2233-9570","version":version,"sources":{},"stages":[]}
def digest(path):
    return sha256(path.read_bytes()).hexdigest()
def record(module, stage, argv):
    started = datetime.now(timezone.utc).isoformat()
    tick = time.monotonic()
    logfile = out / (module + "." + stage + ".log")
    with logfile.open("wb") as stream:
        p = subprocess.run(argv, cwd=out, env=env, stdout=stream, stderr=subprocess.STDOUT)
    manifest["stages"].append({"module":module,"stage":stage,"argv":argv,"start_utc":started,
        "wall_seconds":time.monotonic()-tick,"exit":p.returncode,"log_sha256":digest(logfile)})
    (out/"receipt.json").write_text(json.dumps(manifest,indent=2)+"\n")
    if p.returncode:
        print(logfile.read_text(errors="replace")[-4000:])
        raise SystemExit(p.returncode)
for module in modules:
    local = out / (module + ".lean")
    shutil.copyfile(source / local.name, local)
    manifest["sources"][module] = {"source_sha256":digest(local)}
    flags = ["-DwarningAsError=true"] if module.startswith("Repeated41Tail1913") else []
    record(module,"compile",[lean,"-j1","-DElab.async=false",*flags,"-o",module+".olean",local.name])
    manifest["sources"][module]["object_sha256"] = digest(out/(module+".olean"))
    record(module,"kernel",[checker,"-v",module])
src = out / "Audit.lean"
src.write_text("import Repeated41TailNextBounds9570\n\n"+
    "#print axioms Repeated41TailNext9570.structural_bounds\n"+
    "#print axioms Repeated41Tail1913.structural_bounds\n"+
    "#print axioms Repeated41Tail1913.excluded\n"+
    "#print axioms Repeated41Tail1913Primes.closedLucas\n")
record("Audit","axioms",[lean,"-j1","-DElab.async=false","-DwarningAsError=true",src.name])
result=(out/"Audit.axioms.log").read_text()
for name in ("Repeated41TailNext9570.structural_bounds","Repeated41Tail1913.structural_bounds","Repeated41Tail1913.excluded","Repeated41Tail1913Primes.closedLucas"):
    line=next(line for line in result.splitlines() if name in line)
    if "does not depend on any axioms" not in line:
        proof_axioms = line.split("[",1)[1].split("]",1)[0].split(",")
        assert {a.strip() for a in proof_axioms} <= {"propext","Quot.sound","Classical.choice"}, line
print(result)
