"""Check the annotated finite LRAT application using the pinned ordinary Lean kernel."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"extrema"))
from check import BASE,COMPILER,PIN,kernel,audit
prior,build=map(lambda p:Path(p).resolve(),sys.argv[1:])
build.mkdir(parents=True,exist_ok=True)
version=subprocess.check_output(["lean","+"+PIN,"--version"],text=True).strip()
assert COMPILER in version
(build/"compiler.txt").write_text(version+"\n")
(build/"worker-commit.txt").write_text(os.environ["GITHUB_SHA"]+"\n")
for name in ["IntervalSearch","SpanBounds","Extrema"]:
    path,oid=BASE[name]
    src=prior/path
    assert subprocess.check_output(["git","hash-object",src],text=True).strip()==oid
    shutil.copyfile(src,build/(name+".lean"))
    kernel(build,name)
sample=json.loads((HERE.parent/"search/sample10.json").read_text())
for filename,key in [("sample.cnf","cnf_sha256"),("sample.lrat","certificate_sha256"),
                     ("CatalogueSample.lean","lean_sha256")]:
    assert hashlib.sha256((HERE/filename).read_bytes()).hexdigest()==sample[key]
targets=[("CatalogueCNF","CatalogueCNF.cover_of_lrat"),("AnnotatedRows","CatalogueCNF.cover_of_rows"),
         ("Resolution","Resolution.contradiction"), ("ResolutionBridge","Resolution.unsat_of_replay"),
         ("CatalogueSample","CatalogueSample.complete"), ("CatalogueCounts","CatalogueCNF.equal_mask_of_contains"),
         ("UniqueTen","CatalogueSample.unique_ten")]
for name,_ in targets:
    orig=(HERE if name in ("CatalogueSample","UniqueTen") else HERE.parent/"lean")/(name+".lean")
    shutil.copyfile(orig,build/(name+".lean"))
    kernel(build,name)
verdict=audit(build,"AuditAnnotatedCatalogue",[(m,"Erdos142Interval90."+n) for m,n in targets]+[("UniqueTen","Erdos142Interval90.CatalogueSample.realizes_ten")])
(build/"checker-result.json").write_text(json.dumps({"compiler":version,"source_commit":os.environ["GITHUB_SHA"],
    "native_sample":sample,"verified":verdict},indent=2)+"\n")
