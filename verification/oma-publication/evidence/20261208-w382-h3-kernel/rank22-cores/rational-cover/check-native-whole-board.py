"""Run the ordinary Lean 4.33.1 kernel on the complete physical-row and weighted-credit lemmas."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

lean=Path(sys.argv[1]).resolve()
source=Path(sys.argv[2]).resolve()
out=Path("whole-board-kernel").resolve()
out.mkdir(exist_ok=True)
local=out/source.name
shutil.copyfile(source,local)
version=subprocess.check_output([str(lean),"--version"],text=True).strip()
assert "4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
args=[str(lean),"-o","WholeBoardInequalities.olean",local.name]
start=time.monotonic()
with (out/"kernel.log").open("wb") as log:
    outcome=subprocess.run(args,cwd=out,stdout=log,stderr=subprocess.STDOUT,timeout=500)
elapsed=time.monotonic()-start
log=(out/"kernel.log").read_text(encoding="utf-8",errors="replace")
targets=["OMA.Erdos142Dense23.WeightedCover.selected_bound_with_credit","OMA.Erdos142Dense23.AffineRows.physical_row"]
axioms={}
for name in targets:
    search=re.search(re.escape(name)+r"' depends on axioms:\s*\[([^\]]*)\]",log)
    if search:
        axioms[name]=sorted({x.strip() for x in search.group(1).split(",") if x.strip()})
    elif name+"' does not depend on any axioms" in log:
        axioms[name]=[]
receipt={"version":version,"source_sha256":hashlib.sha256(local.read_bytes()).hexdigest(),
         "stdout_sha256":hashlib.sha256((out/"kernel.log").read_bytes()).hexdigest(),
         "command":args,"exit":outcome.returncode,"elapsed_seconds":elapsed,"axioms":axioms}
(out/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
print("W382_WEIGHTED_PHYSICAL_KERNEL",json.dumps(receipt,sort_keys=True),flush=True)
print(log[-10000:],flush=True)
if outcome.returncode or len(axioms)!=len(targets) or any(set(items)-{"propext","Classical.choice","Quot.sound"} for items in axioms.values()):
    raise SystemExit(1)
