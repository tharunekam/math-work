"""Rebuild the order constructions with pinned Lean and record every axiom audit."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

p = argparse.ArgumentParser()
p.add_argument("--lean", required=True, type=Path)
p.add_argument("--deps", required=True, help="Compiled directories containing EdgePentagons and its imports")
p.add_argument("--receipt", required=True, type=Path)
args = p.parse_args()
base = Path(__file__).resolve().parent
lean = args.lean.resolve()
dependencies = [str(Path(x).resolve()) for x in args.deps.split(os.pathsep)]
modules = ["CyclicRuler", "RegularOrders", "RulerArithmetic", "CubicEvenOrders", "QuadraticTail"]
rows = []
with tempfile.TemporaryDirectory(dir=base) as output:
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([output,*dependencies]))
    for module in modules:
        source = base/(module+".lean")
        command = [str(lean),"-j1","-o",str(Path(output)/(module+".olean")),str(source)]
        run = subprocess.run(command,env=env,capture_output=True,text=True)
        log = run.stdout+run.stderr
        print(log,end="",flush=True)
        if run.returncode or any(x in log for x in ("error:", "warning:", "sorryAx")):
            raise RuntimeError(module)
        rows.append({"module":module,"sha256":hashlib.sha256(source.read_bytes()).hexdigest(),
                     "exit":run.returncode,"axiom_audit":log.strip().splitlines()})
version = subprocess.check_output([str(lean),"--version"],text=True).strip()
args.receipt.write_text(json.dumps({"lean":version,"command":"lean -j1 -o <build>/<module>.olean <module>.lean","modules":rows},indent=2)+"\n")
