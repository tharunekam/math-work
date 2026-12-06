"""Compile one bound for each new physical availability mask and combine the checked groups."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
CENSUS = HERE.parent / "census"
sys.path.insert(0, str(CENSUS))
from accepted_capacities import restore_capacities
from native_project import configure
from rank20_kernel import restore_twenty

SPACE = "Erdos142Interval90.MaskedPartition.Table"
build, prior, lean = (Path(a).resolve() for a in sys.argv[1:])
stock, version, restore = configure(build, prior, lean)
caps = restore_capacities(build, version)["capacities"]
sources = [HERE, CENSUS] + [HERE.parent / p for p in ("lean","forest","unit","extrema","affine","joins","halves")]
staged = set()


def copy(name):
    if name in staged or name in stock.BASE or name == "Std":
        return
    staged.add(name)
    origin = next(p for folder in sources if (p := folder/(name+".lean")).is_file())
    shutil.copyfile(origin, build/origin.name)
    for dep in stock.imports(origin):
        copy(dep)


def emit(name, imports, lines):
    header = ["import "+mod for mod in imports] + ["","namespace "+SPACE,
        "open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped FourTermInterval.GroupedMask",
        "open Erdos142Interval90.MaskedPartition Erdos142Interval90.LongCapacity Erdos142Interval90.Boundary",
        "set_option maxRecDepth 65536","set_option maxHeartbeats 0",""]
    (build/(name+".lean")).write_text("\n".join(header+lines+["end "+SPACE,""]),
                                     encoding="utf-8", newline="\n")
    stock.kernel(build,name)


copy("MaskedPartition")
restore("MaskedPartition")
small = restore_twenty(build,version)
folder = HERE/"matrix/central-compatibility"
manifest = json.loads((folder/"masked-partitions.json").read_bytes())
raw = (folder/"masked-partitions.tsv").read_bytes()
assert sha256(raw).hexdigest() == manifest["assignment_sha256"]
rows = [tuple(map(int,line.split())) for line in raw.splitlines()]
templates = manifest["templates"]
assert len(rows) == 9225 and [r[0] for r in rows] == sorted({r[0] for r in rows})
assert sum(r[3] for r in rows) == 239407
for mask,price,index,words in rows:
    assert 0 <= mask < 2**22 and 0 <= index < len(templates) and words > 0
    available = mask | (((1<<23)-1)<<22)
    start = total = 0
    for size in templates[index]:
        assert 0 < size <= 45
        piece = (available >> start) & ((1<<size)-1)
        total += small[piece] if size <= 20 else caps[size]
        start += size
    assert start == 45 and total == price <= 19

base = "PhysicalMaskedPartition"
head = [f"def sizes : List Nat := {caps}", "theorem known : CapsValid sizes := ForwardCap45.all",
        "abbrev cap20 := MaskCapacity.Table20.cap",
        "theorem oracle20 : Oracle 20 cap20 := MaskCapacity.Table20.upper",
        "def pieces : Nat → List Nat"]
head += [f"  | {i} => {v}" for i,v in enumerate(templates)]
head += ["  | _ => [45]",
    "def valid (r : Nat × Nat) : Bool := decide ((pieces r.2).sum = 45 ∧",
    "    total cap20 sizes (packed r.1) 0 (pieces r.2) ≤ 19)",
    "def Certified (rows : List (Nat × Nat)) : Prop := ∀ r ∈ rows, Local 45 (packed r.1) 19",
    "theorem of_checks {rows : List (Nat × Nat)} (ok : rows.all valid = true) : Certified rows := by",
    "  intro r member", "  have test := List.all_eq_true.mp ok r member",
    "  obtain ⟨length, price⟩ := of_decide_eq_true test",
    "  exact from_tiles oracle20 known (pieces r.2) length price",
    "theorem join {xs ys : List (Nat × Nat)} (left : Certified xs) (right : Certified ys) :",
    "    Certified (xs ++ ys) := by",
    "  intro r member", "  rcases List.mem_append.mp member with l | h",
    "  · exact left r l","  · exact right r h"]
emit(base, ["MaskedPartition","ForwardCap45","MaskCapacity20Complete"], head)


def group(i):
    data = rows[96*i:96*(i+1)]
    tag = f"{i:03}"
    name = base+"Group"+tag
    value = "["+", ".join(f"({a},{k})" for a,_,k,_ in data)+"]"
    emit(name,[base],[f"def rows{tag} : List (Nat × Nat) := {value}",
        f"theorem certified{tag} : Certified rows{tag} := of_checks (by decide +kernel)"])
    return name, "rows"+tag, "certified"+tag


with ThreadPoolExecutor(max_workers=2) as pool:
    groups = list(pool.map(group,range((len(rows)+95)//96)))


def fold(values, combine):
    if len(values) == 1:
        return values[0]
    mid = len(values)//2
    return combine(fold(values[:mid],combine),fold(values[mid:],combine))


root = base+"Complete"
emit(root,[r[0] for r in groups],[
    "def rows : List (Nat × Nat) := "+fold([r[1] for r in groups],lambda a,b:f"({a} ++ {b})"),
    "theorem checked : Certified rows := "+fold([r[2] for r in groups],lambda a,b:f"(join {a} {b})"),
    "theorem bound {s : Nat → Bool} {a i : Nat} (free : Free s 90) (density : count s 0 45 ≤ 21)",
    "    (listed : (a,i) ∈ rows) (origin : allowed (mask s 0 45) = a) : count s 0 90 ≤ 40 :=",
    "  Erdos142Interval90.MaskedPartition.upper40 free origin density (checked (a,i) listed)"])
exports = stock.audit(build,"AuditPhysicalMaskedPartition",
    [("MaskedPartition","Erdos142Interval90.MaskedPartition."+n) for n in ("supported","suffix","upper40")]
    + [(root,SPACE+"."+n) for n in ("checked","bound")])
receipt = dict(worker=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],compiler=version,
               command=sys.argv,patterns=len(rows),templates=len(templates),modules=2+len(groups),
               enumerated_population21=sum(r[3] for r in rows),table_sha256=manifest["assignment_sha256"],
               axioms=exports,stock_population21_completeness=False,exit_status=0)
(build/"masked-partition-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt),flush=True)
