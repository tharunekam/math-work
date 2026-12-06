"""Combine independent stock certificates without replacing colliding mathematical modules."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"extrema"))
from check import COMPILER,PIN,audit,kernel
from order import generate

ROOT=Path(sys.argv[1]).resolve()
closure,adjacent,merged=ROOT/"extension",ROOT/"adjacent",ROOT/"merged"
merged.mkdir(exist_ok=True)
ext=json.loads((closure/"checker-result.json").read_bytes())
other=json.loads((adjacent/"checker-result.json").read_bytes())
assert ext["exit_code"]==0 and ext["prior"]=="ea256c557a19175ef7970286c71faa34f7479641"
assert ext["worker"] in (os.environ["GITHUB_SHA"],"1dcc899bf0702400ea4c823309c5cd8d18857076")
assert other["exit_status"]==0 and other["worker"]=="fc105956bbf4a0a863ba88fad6ab32f2a39f6081"
assert other["shards"]==24 and other["sorted_mask_sha256"]=="78f1cfb7953301e3667618667eb33e0af6221daaa8cdcd004743e09820026bfe"
for src in (closure,adjacent):
    for path in sorted(src.glob("*.olean")):
        source=path.with_suffix(".lean")
        assert source.is_file() and path.stat().st_size
        out=merged/path.name
        if out.exists():
            assert (merged/source.name).read_bytes()==source.read_bytes(),source.name
        else:
            shutil.copyfile(path,out)
            shutil.copyfile(source,merged/source.name)
generate(merged)
for module in ("CatalogueOrder","Conditional44"):
    if module=="Conditional44":
        shutil.copyfile(HERE/(module+".lean"),merged/(module+".lean"))
    kernel(merged,module)
decls=[("CatalogueOrder","Erdos142Interval90.CatalogueOrder.same"),
       ("CatalogueOrder","Erdos142Interval90.CatalogueOrder.listed"),
       ("CatalogueOrder","Erdos142Interval90.CatalogueOrder.size_and_mask"),
       ("Conditional44","Erdos142Interval90.CertifiedContiguous.of_original_coverage")]
version=subprocess.check_output(["lean","+"+PIN,"--version"],text=True).strip()
assert COMPILER in version
record=dict(worker=os.environ["GITHUB_SHA"],lean=version,extensions_source=ext["worker"],
            adjacent_source=other["worker"],adjacent_ordinary_kernel=47539218474,
            members=2892,requires_coverage=47539933452,axioms=audit(merged,"AuditConditional44",decls),
            exit_status=0,sources={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(merged.glob("*.lean"))})
(merged/"conditional44.receipt.json").write_text(json.dumps(record,indent=2)+"\n")
print(json.dumps({k:v for k,v in record.items() if k!="sources"},indent=2))
