"""Record the ordinary kernel result for the complete even-fourteen parity case."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
root=Path(sys.argv[1])
source=Path("EvenFourteen.lean")
expected=json.loads((Path(__file__).with_name("manifest.json")).read_bytes())["lean_sha256"]
assert sha256(source.read_bytes()).hexdigest()==expected
version=subprocess.check_output(["lake","env","lean","--version"],text=True).strip()
assert "4.33.1" in version and "819816b" in version,version
cmd=["lake","env","lean","-DwarningAsError=true","-M4096","-o","EvenFourteen.olean",source.name]
proc=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=3600)
(root/"stdout.txt").write_bytes(proc.stdout)
(root/"stderr.txt").write_bytes(proc.stderr)
out=proc.stdout.decode("utf-8")
names=["OMA.Erdos142Even14."+s for s in ("classify_even14","even14_opposite","even14_total")]
report={"commit":os.environ["GITHUB_SHA"],"version":version,"command":cmd,"exit":proc.returncode,
        "source_sha256":expected,"stdout":out,"stderr":proc.stderr.decode("utf-8")}
(root/"original.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report),flush=True)
assert proc.returncode==0 and not proc.stderr and not re.search(r"(?m)\b(?:error|warning):|\bsorryAx\b",out)
rows=dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",out))
for name in names:assert name in rows and set(a.strip() for a in rows[name].split(",")) <= {"propext","Quot.sound","Classical.choice"}
assert Path("EvenFourteen.olean").stat().st_size>0
