"""Run the unmodified 4.33.1 compiler and audit every named theorem message."""
from pathlib import Path
from hashlib import sha256
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "RamseyOddAtomicBoxes.lean"
OUT = Path(sys.argv[1]).resolve()
OUT.mkdir(parents=True, exist_ok=True)
lean = os.environ["NATIVE_LEAN"]
names = {"Erdos77OddAtomic."+name for name in
         ("boxPrefix_sound", "all_box_checks", "every_box", "five_star_endpoint")}
allowed = {"propext", "Classical.choice", "Quot.sound"}
version = subprocess.check_output([lean, "--version"], text=True).strip()
assert "4.33.1" in version and "819816b2e0a3" in version
cmd = [lean, "-j1", "-DwarningAsError=true", "--json", "--root="+str(ROOT),
       "-o", str(OUT / "RamseyOddAtomicBoxes.olean"), str(SOURCE)]
run = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
(OUT/"stdout.jsonl").write_bytes(run.stdout)
audits = {}
unexpected = []
for line in run.stdout.splitlines():
    msg = json.loads(line)
    data = msg.get("data", msg.get("message", ""))
    if msg.get("severity") != "information":
        unexpected.append(msg)
    else:
        match = re.search(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", data)
        if not match or match.group(1) in audits:
            unexpected.append(msg)
        else:
            audits[match.group(1)] = [x.strip() for x in (match.group(2) or "").split(",") if x.strip()]
ok = run.returncode == 0 and not unexpected and set(audits) == names and all(set(v) <= allowed for v in audits.values())
receipt = dict(accepted=ok, compiler=version, commit=os.environ.get("SOURCE_SHA"),
               source_sha256=sha256(SOURCE.read_bytes()).hexdigest(), command=cmd,
               exit_code=run.returncode, audits=audits, unexpected=unexpected,
               stdout_sha256=sha256(run.stdout).hexdigest())
(OUT/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
print(json.dumps(receipt,ensure_ascii=True))
sys.exit(0 if ok else 1)
