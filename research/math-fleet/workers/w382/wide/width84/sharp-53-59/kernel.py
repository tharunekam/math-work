"""Check an exact upper-bound partition and preserve the original source, object and command receipts."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

here = Path(__file__).resolve().parent
geometry = here.parent
worker = geometry.parents[1]
sys.path.insert(0, str(worker / "extrema"))
from check import COMPILER, PIN, audit, kernel, sha

stage, index = sys.argv[1:]
build = Path("build").resolve()
generated = Path("sharp-generated").resolve()
target = Path("sharp-" + stage + "-" + index).resolve()
target.mkdir(exist_ok=True)
manifest = json.loads((here / "source-manifest.json").read_text())
exports = json.loads((generated / "exports.json").read_text())
compiler = subprocess.check_output(["lean", "+" + PIN, "--version"], text=True).strip()
assert COMPILER in compiler and (build / "MaskCapacity20Complete.olean").is_file()
declarations = []
if stage == "core":
    old = Path("prior/research/math-fleet/workers/w128/extrema/Extrema.lean")
    raw = old.read_bytes()
    assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == "a91c26ff6ca9e331a49b816bf8dda6ea87b0f67c"
    sources = [old, worker / "census/sparse-midpoint/Sparse33Logic.lean"]
    sources.extend(geometry / (m+".lean") for m in
                   ["BitPropagation","InteriorCapacity","ExteriorSearch","ExteriorPartition"])
    sources.extend(here / (m+".lean") for m in
                   ["ProtectedThinning","ReflectedExterior","SharpExterior5359","ExtremalWitnesses"])
    sources.append(generated / "Sharp5359Calibration.lean")
    for module, names in {
        "ProtectedThinning": ["choose_interval","dominates"],
        "ReflectedExterior": ["reflected_free","reflected_count","known_reverse","missing_reverse","transport","transport_upper"],
        "SharpExterior5359": ["upper_of_cases","attained","attained_swapped"],
        "ExtremalWitnesses": ["all_eight","all_free_and_attain","each_is_maximal"],
    }.items():
        declarations.extend((module,"Erdos142Interval90."+module+"."+n) for n in names)
    declarations.extend(("Sharp5359Calibration",n) for n in exports["Sharp5359Calibration"])
elif stage == "part":
    lane = manifest["lanes"][int(index)]
    assert lane["lane"] == int(index) and 0 <= int(index) < 32
    sources = [generated / (name+".lean") for name in lane["modules"]]
    declarations = [(name,decl) for name in lane["modules"] for decl in exports[name]]
elif stage == "join":
    receipts = [json.loads(p.read_text()) for p in Path("parts").glob("**/result-part-*.json")]
    assert len(receipts) == 32 and {int(r["index"]) for r in receipts} == set(range(32))
    for receipt in receipts:
        assert (receipt["commit"],receipt["compiler"],receipt["exit_status"]) == (os.environ["GITHUB_SHA"],compiler,0)
        names = manifest["lanes"][int(receipt["index"])]["modules"]
        assert set(names) == set(receipt["modules"])
        for name in names:
            module = receipt["modules"][name]
            assert module["source_sha256"] == manifest["parts"][name]["sha256"]
            assert module["object_sha256"] == sha(build / (name+".olean"))
    sources = [generated / "Sharp5359Complete.lean"]
    declarations = [("Sharp5359Complete",name) for name in exports["Sharp5359Complete"]]
else:
    raise ValueError(stage)
records = {}
for src in sources:
    name = src.stem
    shutil.copyfile(src,build/src.name)
    kernel(build,name)
    for suffix in (".lean",".olean",".command",".log"):
        item = build/(name+suffix)
        shutil.copyfile(item,target/item.name)
    records[name] = {"source_sha256":sha(src),"object_sha256":sha(build/(name+".olean")),
                     "command":(build/(name+".command")).read_text().strip(),
                     "stdout":(build/(name+".log")).read_text(),"exit_status":0}
check_name = "AuditSharp5359"+stage.title()+index
axioms = audit(build,check_name,declarations)
for suffix in (".lean",".jsonl",".command"):
    p=build/(check_name+suffix)
    if p.is_file():
        shutil.copyfile(p,target/p.name)
receipt={"commit":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":compiler,
         "stage":stage,"index":index,"modules":records,"axioms":axioms,"exit_status":0}
(target/("result-"+stage+"-"+index+".json")).write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt))
