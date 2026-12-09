"""Verify the two exact local-support theorems after their public inputs have passed."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
local, prime = (Path(p).resolve() for p in sys.argv[1:])
proof = "Catalogue53791Exact"
version = subprocess.check_output(["lean", "--version"], text=True).strip()
if "version 4.33.1," not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
    raise SystemExit("Unexpected Lean toolchain: " + version)
local_receipt = json.loads((local/"local-law-receipt.json").read_text())
prime_receipt = json.loads((prime/"receipt.json").read_text())
if any(r["kernel"]["exit"] or r["compiler"]["exit"] for r in local_receipt["modules"].values()):
    raise SystemExit("Local law suite did not completely pass")
fixed_modules = {
    "Repeated41TailOddMultiplier", "Repeated41TailRows", "Support53791CatalogueCore",
    "Catalogue53791Exclusion", "CatalogueFactorialCriterion", "CatalogueFactorialBlocks",
    "CatalogueFactorialNumbers", "CatalogueFactorialReduction", "CatalogueFactorialValue",
    "CatalogueFactorialPrimes"
}
first_focused = prime_receipt.get("focused_from")
if first_focused is None:
    interval_modules = {f"CatalogueFactorialInterval{i:02d}" for i in range(30)}
else:
    if not isinstance(first_focused, int) or not 0 <= first_focused < 30:
        raise SystemExit("Invalid start index in focused interval receipt")
    interval_modules = {"CatalogueFactorialFast", "CatalogueFactorialFastTransfer"}
    interval_modules.update(f"CatalogueFactorialInterval{i:02d}" for i in range(first_focused))
    interval_modules.update(f"CatalogueFactorialFastData{i:02d}" for i in range(first_focused, 30))
if set(prime_receipt["modules"]) != fixed_modules | interval_modules or any(r["independent_checker"]["exit"] or r["compiler"]["exit"]
        for r in prime_receipt["modules"].values()):
    raise SystemExit("Factorial primality suite did not completely pass")
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
shutil.copyfile(HERE/(proof+".lean"), local/(proof+".lean"))
env = {**os.environ, "LEAN_PATH": os.pathsep.join([str(local),str(prime)]), "LEAN_NUM_THREADS":"1"}
report = {"version":version, "source_sha256":sha(local/(proof+".lean")),
          "local_receipt_sha256":sha(local/"local-law-receipt.json"),
          "prime_receipt_sha256":sha(prime/"receipt.json")}
expected_names = {"Erdos1052.Catalogue53791."+s for s in (
    "both_successor_witnesses","exact_305_for_successor_law","exact_290_for_successor_law")}
allowed = {"propext","Quot.sound","Classical.choice"}
for tag, cmd in [("compiler",["lean","--root=.","-j1","-DElab.async=false","-DwarningAsError=true","-o",
                               proof+".olean",proof+".lean"]),("kernel",["leanchecker",proof])]:
    start = time.monotonic()
    proc = subprocess.run(cmd, cwd=local,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log = local/(proof+"."+tag+".log")
    log.write_bytes(proc.stdout)
    report[tag] = {"command":cmd,"exit":proc.returncode,"seconds":round(time.monotonic()-start,3),
                   "log_sha256":sha(log)}
    if tag=="compiler" and not proc.returncode:
        report["object_sha256"] = sha(local/(proof+".olean"))
        content = " ".join(proc.stdout.decode().split())
        pairs = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",content)
        found = {name:[v.strip() for v in text.split(",")] for name,text in pairs}
        report["printed_axioms"] = found
    (local/"exact-local-law-receipt.json").write_text(json.dumps(report,indent=2)+"\n")
    if proc.returncode:
        raise SystemExit(proc.returncode)
    if tag=="compiler" and (set(found)!=expected_names or any(set(v)-allowed for v in found.values())):
        raise SystemExit("Unexpected declarations or axioms in stock audit")
    print(proof,tag,"passed",flush=True)
