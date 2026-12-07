import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from shutil import copyfile

packet, out = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
index = int(sys.argv[3])
out.mkdir(parents=True, exist_ok=True)
os.chdir(out)
env = dict(os.environ, LEAN_PATH=str(out))
copyfile(packet/"SevenResidue.lean", out/"SevenResidue.lean")
reports = []
def check(name, expected):
    cmd = ["lean", "-j1", "-o", name+".olean", name+".lean"]
    run = subprocess.run(cmd,env=env,capture_output=True,text=True)
    log = run.stdout+run.stderr
    print(log,flush=True)
    Path(name+".log").write_text(log)
    if run.returncode or "sorryAx" in log or "warning:" in log:
        raise RuntimeError(name + ": " + str(run.returncode))
    seen = re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log)
    if set(seen)!=set(expected) or len(seen)!=len(expected):
        raise RuntimeError("axiom reports differ: "+str(seen))
    for listed in re.findall(r"depends on axioms:\s*\[([^]]*)\]", log):
        if {t.strip() for t in listed.split(",") if t.strip()} - {"propext", "Classical.choice","Quot.sound"}:
            raise RuntimeError("unexpected axiom "+listed)
    sha=lambda name:hashlib.sha256(Path(name).read_bytes()).hexdigest()
    reports.append(dict(command=cmd,source_sha256=sha(name+".lean"),object_sha256=sha(name+".olean"),names=seen,status=run.returncode))
    Path("kernel.json").write_text(json.dumps(dict(head=os.environ["GITHUB_SHA"],version=subprocess.check_output(["lean","--version"],text=True).strip(),results=reports),indent=2)+"\n")
check("SevenResidue",[])
for B,C in [(1,2),(1,3),(2,3)]:
    for b in range(7):
        c=index
        name=f"SevenResidue{B}{C}{b}{c}"
        thm=f"reject_{B}_{C}_{b}_{c}"
        src=f"""import SevenResidue
namespace Erdos132.SevenResidue
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
theorem {thm} : rejects {B} {C} {b} {c} = true := by decide +kernel
#print axioms {thm}
end Erdos132.SevenResidue
"""
        Path(name+".lean").write_text(src)
        check(name,["Erdos132.SevenResidue."+thm])
