"""Recheck a page of the original width-45 proof against its geometric source clauses."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import zlib

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"extrema"))
from check import BASE,COMPILER,PIN,audit,kernel
from generate_prefix import create

prior,build=[Path(p).resolve() for p in sys.argv[1:]]
build.mkdir(parents=True,exist_ok=True)
version=subprocess.check_output(["lean","+"+PIN,"--version"],text=True).strip()
assert COMPILER in version
(build/"compiler.txt").write_text(version+"\n")
(build/"worker-commit.txt").write_text(os.environ["GITHUB_SHA"]+"\n")
archive=HERE.parent/"search/catalogue-resolution"
manifest=json.loads((archive/"manifest.json").read_bytes())
assert manifest["sha256"]=="fd950209e59dd7661007161f8448a56d807b6fa8564a2523afbe1766708a2e67"
first=manifest["parts"][0]
part=(archive/first["name"]).read_bytes()
assert hashlib.sha1(b"blob "+str(len(part)).encode()+b"\0"+part).hexdigest()==first["sha"]
first_lines=zlib.decompressobj(31).decompress(part).splitlines(keepends=True)[:96]
prefix=HERE/"catalogue-prefix.jsonl.gz"
assert len(first_lines)==96 and gzip.decompress(prefix.read_bytes())==b"".join(first_lines)
meta=create(prefix,build)
assert meta==json.loads((HERE/"prefix-metadata.json").read_bytes())
for name in ("IntervalSearch","SpanBounds","Extrema"):
    path,original=BASE[name]
    src=prior/path
    assert subprocess.check_output(["git","hash-object",src],text=True).strip()==original
    shutil.copyfile(src,build/(name+".lean"));kernel(build,name)
for name in ("CatalogueCNF","AnnotatedRows","Resolution","ResolutionBridge","ResolutionPages","ResolutionGeometry","ResolutionWindows"):
    shutil.copyfile(HERE.parent/"lean"/(name+".lean"),build/(name+".lean"));kernel(build,name)
for name in meta["modules"]:
    kernel(build,name)
names=[("CataloguePrefixInput","Erdos142Interval90.CataloguePrefix.satisfied"),
       ("CataloguePrefixPage","Erdos142Interval90.CataloguePrefix.all_rows")]
verdict=audit(build,"AuditGroundPrefix",names)
(build/"checker-result.json").write_text(json.dumps({"compiler":version,"worker":os.environ["GITHUB_SHA"],"page":meta,"axioms":verdict},indent=2)+"\n")
