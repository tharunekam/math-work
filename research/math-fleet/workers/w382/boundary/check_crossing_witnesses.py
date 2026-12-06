"""Compile the concrete crossing witnesses and the population-22 reduction."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import subprocess
import sys
import zipfile

HERE = Path(__file__).resolve().parent
CENSUS = HERE.parent / "census"
sys.path.insert(0, str(CENSUS))
from native_project import configure
from census22_base import unpack

build, executable = (Path(arg).resolve() for arg in sys.argv[1:3])
stock, version, _ = configure(build, build, executable)
receipt = json.loads((HERE.parent / "checker/population22-base-original.json").read_bytes())
archive = receipt["artifact"]
assert receipt["compiler"] == version and receipt["exit_status"] == 0
raw = subprocess.check_output(["gh", "api",
    f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/{archive['id']}/zip"])
assert len(raw) == archive["bytes"] and hashlib.sha256(raw).hexdigest() == archive["sha256"]
with zipfile.ZipFile(io.BytesIO(raw)) as zs:
    for path in zs.namelist():
        name = PurePosixPath(path).name
        if name in ("census22-base.tar.gz", "census22-base.tar.sha256"):
            (build/name).write_bytes(zs.read(path))
assert hashlib.sha256((build/"census22-base.tar.gz").read_bytes()).hexdigest() == receipt["archive_sha256"]
unpack(build/"census22-base.tar.gz",build)
base = json.loads((build/"population22-base.json").read_bytes())
assert base["worker"] == receipt["worker"] and base["compiler"] == version and base["exit_status"] == 0
def compile_worker_module(folder, name):
    source = HERE.parent / folder / (name+".lean")
    dest = build/source.name
    if dest.exists():
        assert dest.read_bytes() == source.read_bytes()
    else:
        shutil.copyfile(source,dest)
    stock.kernel(build,name)

for folder, name in (("lean","Parity"),("lean","Orientation"),("joins","DenseHalfIndex"),
                     ("boundary","CrossingWitness")):
    compile_worker_module(folder, name)

record = json.loads((HERE/"crossing-residuals.json").read_bytes())
raw = (HERE/"crossing-residuals21.tsv").read_bytes()
assert hashlib.sha256(raw).hexdigest() == record["unordered21_witnesses_sha256"]
rows = []
for line in raw.splitlines():
    left, right, code = map(int,line.split())
    step, start = divmod(code,90)
    rows.append((left,right,start,step))
    if left != right:
        rows.append((right,left,89-(start+3*step),step))
assert len(rows) == record["equal_population"]["both"] == 8768
for left,right,start,step in record["asymmetric_witnesses"]:
    rows.append((left,right,start,step))
    rows.append((right,left,89-(start+3*step),step))
assert len(rows) == 8784
mixed = json.loads((HERE / "paired-22-20.json").read_bytes())
pairs20 = (HERE / "paired-22-20.tsv").read_bytes()
assert hashlib.sha256(pairs20).hexdigest() == mixed["witnesses_sha256"]
total20 = 0
for line in pairs20.splitlines():
    left, right, start, step = map(int, line.split())
    assert left.bit_count() == 22 and right.bit_count() == 20
    rows.append((left, right, start, step))
    rows.append((right, left, 89-(start+3*step), step))
    total20 += 1
assert total20 == 3338 == mixed["coupled"]["both"]
assert len(rows) == 15460
assert len({(l,r) for l,r,_,_ in rows}) == len(rows)
rows.sort()
ns = "Erdos142Interval90.CrossingWitness"
def module(name, deps, content):
    text = ["import "+d for d in deps]+["", "namespace "+ns+".Original", "open "+ns,
        "set_option maxRecDepth 65536", "set_option maxHeartbeats 0", *content, "end "+ns+".Original", ""]
    (build/(name+".lean")).write_text("\n".join(text),encoding="utf-8",newline="\n")
    stock.kernel(build,name)

def group(i):
    name = f"OriginalPair{i:03}"
    block = rows[96*i:96*(i+1)]
    literal = ",".join(f"⟨{l},{r},{a},{d}⟩" for l,r,a,d in block)
    module(name,["CrossingWitness"],[f"def block{i:03} : List Witness := [{literal}]",
        f"theorem checked{i:03} : block{i:03}.all Witness.valid = true := by decide +kernel"])
    return name

def balanced(parts):
    if len(parts) == 1:
        return parts[0]
    mid = len(parts)//2
    return f"({balanced(parts[:mid])} ++ {balanced(parts[mid:])})"

indices = list(range((len(rows)+95)//96))
with ThreadPoolExecutor(max_workers=2) as pool:
    groups = list(pool.map(group,indices))
root = "AllOriginalCrossings"
module(root,groups,["open FourTermInterval FourTermInterval.Extrema",
    "def rows : List Witness := "+balanced([f"block{i:03}" for i in indices]),
    "theorem checked : rows.all Witness.valid = true := by", "  unfold rows",
    "  simp only [List.all_append, "+", ".join(f"checked{i:03}" for i in indices)+", Bool.and_self]",
    "theorem no_selection {r : Witness} (listed : r ∈ rows) {s : Nat → Bool} (free : Free s 90)",
    "    (front : mask s 0 45 = r.left) (back : mask (Erdos142Interval90.Orientation.reflect 90 s) 0 45 = r.right) : False :=",
    "  excludes_of_list checked listed free front back"])

physical_axioms = stock.audit(build,"AuditPhysicalCrossings",
    [("CrossingWitness",ns+".Witness.excludes"),(root,ns+".Original.checked"),(root,ns+".Original.no_selection")])
physical = {"source":os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],"compiler":version,
    "ordered_pairs":len(rows),"axioms":physical_axioms,"complete_domain_classification":False,"exit_status":0}
(build/"physical-crossings-receipt.json").write_text(json.dumps(physical,indent=2)+"\n")
print(json.dumps(physical),flush=True)
for name in ("ThreeParityCases","CatalogueCNF","DenseSides","ExactPopulation"):
    compile_worker_module("lean",name)
compile_worker_module("joins","ContiguousPairs")

aliases = ["CertifiedIndex.leaf", "CertifiedIndex.fork", "dense_of_index", "upper42_of_dense22"]
audited = stock.audit(build,"AuditOriginalCrossings",
    [("DenseHalfIndex","Erdos142Interval90.DenseHalves."+n) for n in aliases]
    + [("ContiguousPairs","Erdos142Interval90.ContiguousPairs."+n)
       for n in ("Excluded.swap","upper_of_exact","upper40","upper41")]
    + [("CrossingWitness",ns+".Witness.excludes"),(root,ns+".Original.checked"),(root,ns+".Original.no_selection")])
result = {"source": os.environ["GITHUB_SHA"],"run":os.environ["GITHUB_RUN_ID"],
    "compiler":version,"base_artifact_id":archive["id"],"base_artifact_sha256":archive["sha256"],
    "ordered_pairs":len(rows),"modules":groups,"original_classes":[[21,21,8768],[22,21,8],[21,22,8],[22,20,3338],[20,22,3338]],
    "axioms":audited,"exit_status":0,"unconditional_global_upper42":False}
(build/"crossing-witnesses-receipt.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps(result),flush=True)
