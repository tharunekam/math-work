"""Rebuild the two certificates, independently verify them and record each exact margin."""
import hashlib
import json
import os
from fractions import Fraction
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
args = ["--mask","16383","--heavy","0,1,2,3,4,5,6,7","--order","8,9","--order","8,11","--order","8,12"]
env = {**os.environ, "OPENBLAS_NUM_THREADS":"1"}
for alpha, bound in [("9/25", Fraction(27,800)), ("3/8", Fraction(5,128))]:
    packet = out / ("certificate-"+alpha.replace("/","-")+".json")
    subprocess.run([sys.executable, "search.py", *args, "--alpha", alpha, "--node-limit","2400","--output",str(packet)], cwd=here, env=env, check=True)
    checked = subprocess.run([sys.executable, "check.py", *args, "--alpha",alpha,"--certificate",str(packet)], cwd=here, check=True, text=True, capture_output=True)
    report = json.loads(checked.stdout)
    assert report["sha256"]==hashlib.sha256(packet.read_bytes()).hexdigest()
    saving = min(Fraction(k["uniform_saving"]) for k in report["leaves"])
    assert saving>0 and Fraction(1,25)-saving<=bound
    report["uniform_ordered_energy_upper"] = str(Fraction(1,25)-saving)
    (out/("receipt-"+alpha.replace("/","-")+".json")).write_text(json.dumps(report,indent=2)+"\n")
    print(alpha,len(report["leaves"]),"leaves; uniform energy <=",report["uniform_ordered_energy_upper"],flush=True)
