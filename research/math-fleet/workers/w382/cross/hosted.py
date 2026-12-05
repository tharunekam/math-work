"""Compile the complete transposed 23-by-23 parity catalogue exclusion."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"extrema"))
from check import BASE,COMPILER,PIN,audit,kernel
from generate import generate

prior,build=[Path(p).resolve() for p in sys.argv[1:]]
build.mkdir(exist_ok=True,parents=True)
version=subprocess.check_output(["lean","+"+PIN,"--version"],text=True).strip()
assert COMPILER in version
(build/"compiler.txt").write_text(version+"\n")
(build/"worker-commit.txt").write_text(os.environ["GITHUB_SHA"]+"\n")
for name in ("IntervalSearch","SpanBounds","Extrema"):
    path,original=BASE[name]
    src=prior/path
    assert subprocess.check_output(["git","hash-object",src],text=True).strip()==original
    shutil.copyfile(src,build/(name+".lean"))
    kernel(build,name)
for name in ("Parity","CatalogueCNF","CrossRows","CrossTable"):
    shutil.copyfile(HERE.parent/"lean"/(name+".lean"),build/(name+".lean"))
    kernel(build,name)
groups=generate(build)
for name in ["CrossValues",*groups,"CrossCatalogue"]:
    kernel(build,name)
meta=json.loads((HERE.parent/"search/cross-catalogues.json").read_bytes())
assert meta["ordered_pairs"]==2892**2
decl=[("CrossCatalogue","Erdos142Interval90.CrossCatalogue.excludes"),
      ("CrossCatalogue","Erdos142Interval90.CrossCatalogue.checked")]
result={"compiler":version,"worker":os.environ["GITHUB_SHA"],"modules":len(groups)+9,
        "source_sha256":{f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in sorted(build.glob("*.lean"))},
        "catalogue":meta,"axioms":audit(build,"AuditCrossCatalogue",decl)}
(build/"checker-result.json").write_text(json.dumps(result,indent=2)+"\n")
