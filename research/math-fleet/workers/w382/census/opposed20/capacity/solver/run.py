"""Run the pinned native solver, preserve its verdict, and independently replay any proof."""
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import time

here = Path(__file__).resolve().parent
lean, cnf, output = (Path(s).resolve() for s in sys.argv[1:4])
solver = lean.with_name("cadical")
output.mkdir(parents=True, exist_ok=True)

def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def record(path, data):
    path.write_text(json.dumps(data, indent=2)+"\n", encoding="utf-8")

def execute(command, destination, *, bound_proof=False):
    def limit_file_size():
        room = min(8*1024**3, shutil.disk_usage(output).free-2*1024**3)
        if room <= 0:
            raise RuntimeError("Insufficient space for a resolution trace")
        resource.setrlimit(resource.RLIMIT_FSIZE, (room,room))
    started = time.monotonic()
    with destination.open("wb") as log:
        completed = subprocess.run(list(map(str,command)), stdout=log, stderr=subprocess.STDOUT,
                                   preexec_fn=limit_file_size if bound_proof else None)
    return {"command":list(map(str,command)), "exit_status":completed.returncode,
            "seconds":time.monotonic()-started, "log":destination.name,
            "log_sha256":digest(destination)}

assert digest(solver) == "8e92f427cfb72072fc605ec6d5f641443c35921b29c39ab2f027776cd533afce"
assert digest(cnf) == "80a9c0daecc9284241dbf8a0d21e0f21c133a86e76ff0a554cd5addbba96e58b"
lean_version = subprocess.check_output([lean,"--version"],text=True).strip()
solver_version = subprocess.check_output([solver,"--version"],text=True).strip()
assert "4.33.1" in lean_version and "819816b2" in lean_version
assert "2.1.2" in solver_version
source = here/"ReplayLRAT.lean"
fixtures = []
for name, body in [("unsat","1 0\n-1 0\n"), ("sat","1 0\n1 0\n")]:
    (output/(name+".cnf")).write_text("p cnf 1 2\n"+body)
fixture = output/"fixture.lrat"
fixture.write_text("3 0 1 2 0\n")
for name, expected in [("unsat",0),("sat",1)]:
    result = execute([lean,"-DwarningAsError=true","--run",source,output/(name+".cnf"),fixture],
                     output/("fixture-"+name+".log"))
    result["expected_exit_status"] = expected
    fixtures.append(result)
    assert result["exit_status"] == expected and "LRAT_CHECK" in (output/result["log"]).read_text(), result
report = {"sha":os.environ["GITHUB_SHA"], "run_id":os.environ["GITHUB_RUN_ID"],
          "lean_version":lean_version,"solver_version":solver_version,
          "solver_sha256":digest(solver),"formula_sha256":digest(cnf),
          "verifier_sha256":digest(source),"fixtures":fixtures,"global_kernel_verdict":"PENDING"}
trace = output/"crossing.lrat"
result = execute([solver,"--lrat","--binary","-t","14400",cnf,trace],
                 output/"cadical.log",bound_proof=True)
report["solver"] = result
rc = result["exit_status"]
report["trace_bytes"] = trace.stat().st_size if trace.is_file() else 0
report["solver_verdict"] = {0:"UNKNOWN",10:"SAT",20:"UNSAT"}.get(rc,"EXECUTION_ERROR")
record(output/"solver.json",report)
if rc == 20:
    assert trace.is_file() and trace.stat().st_size
    report["trace_sha256"] = digest(trace)
    check = execute([lean,"-DwarningAsError=true","--run",source,cnf,trace], output/"replay.log")
    report["lrat_replay"] = check
    record(output/"solver.json",report)
    assert check["exit_status"] == 0 and "accepted=true" in (output/check["log"]).read_text(), check
elif rc == 10:
    output_lines = (output/"cadical.log").read_text().splitlines()
    values = [int(t) for line in output_lines if line.startswith("v ") for t in line[2:].split()]
    points = {v-1 for v in values if 1 <= v <= 90}
    assert len([a for a in points if a<45])>=21 and len([a for a in points if a>=45])>=20
    assert all(any((start+k*d) not in points for k in range(4))
               for d in range(1,30) for start in range(90-3*d))
    report["physical_counterexample"] = sorted(a+1 for a in points)
elif rc != 0:
    raise RuntimeError("Native solver failed; read cadical.log and solver.json")
record(output/"solver.json",report)
print(json.dumps(report), flush=True)
