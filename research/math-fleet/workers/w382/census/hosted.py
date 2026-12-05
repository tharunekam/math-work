"""Verify each prefix search and its final catalogue in the pinned kernel."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"extrema"))
from check import BASE, COMPILER, PIN, kernel, audit
from split import build as generate

width=int(sys.argv[1])
prior,output=(Path(a).resolve() for a in sys.argv[2:])
output.mkdir(exist_ok=True,parents=True)
version=subprocess.check_output(["lean","+"+PIN,"--version"],text=True).strip()
assert COMPILER in version
(output/"compiler.txt").write_text(version+"\n")
(output/"worker-commit.txt").write_text(os.environ["GITHUB_SHA"]+"\n")
for name in ["IntervalSearch","SpanBounds","Extrema"]:
    path,blob=BASE[name]
    origin=prior/path
    assert subprocess.check_output(["git","hash-object",origin],text=True).strip()==blob
    shutil.copyfile(origin,output/(name+".lean"))
    kernel(output,name)
for name in ["TruthColumns","TruthSelections","CompressedCatalogue"]:
    shutil.copyfile(HERE.parent/"lean"/(name+".lean"),output/(name+".lean"))
    kernel(output,name)
manifest=json.loads((HERE/f"width{width}.json").read_text())
assert generate(output,width,{22:13,23:14}[width])==manifest
names=list(manifest["source_sha256"])
assert all(sha256((output/(n+".lean")).read_bytes()).hexdigest()==manifest["source_sha256"][n] for n in names)
kernel(output,names[0])
for level in range(manifest["prefix_depth"],-1,-1):
    block=[name for name in names if f"Level{level:02}Part" in name]
    assert block
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(lambda n:kernel(output,n),block))
kernel(output,names[-1])
verdict=audit(output,"AuditDenseCensus",[(names[-1],manifest["final_declaration"])])
(output/"census-receipt.json").write_text(json.dumps(
    {"source_commit":os.environ["GITHUB_SHA"],"compiler":version,"compiled_modules":len(names)+6,
     "catalogue_size":manifest["catalogue_size"],"minimum_population":manifest["minimum_population"],
     "prefix_states":sum(manifest["states_deepest_first"]),"axiom_audit":verdict},indent=2)+"\n")
