"""Check the exact reindexing from physical ten-bit census fibres to the 24 geometric ranges."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
CENSUS = HERE.parent / "census"
sys.path.insert(0, str(CENSUS))
from census22_slices import bst_source, read_inputs
from native_project import configure

NAMESPACE = "FourTermInterval.CatalogueRouting"
build, prior, exe = (Path(item).resolve() for item in sys.argv[1:])
stock, version, restore = configure(build, prior, exe)
(build / "CatalogueRouting.lean").write_bytes((HERE / "CatalogueRouting.lean").read_bytes())
restore("CatalogueRouting")
plan, buckets, _ = read_inputs()
raw = (CENSUS / "population22.u64le").read_bytes()
ordered = [w for w, in struct.iter_unpack("<Q", raw)]
ranges = json.loads((HERE.parent / "forest/full22-plan.json").read_bytes())["parts"]
assert len(ranges) == 24 and ranges[0]["first"] == 0 and ranges[-1]["stop"] == len(ordered)
assert all(a["stop"] == b["first"] for a,b in zip(ranges,ranges[1:]))
assert sorted(w for bucket in buckets for w in bucket) == ordered


def emit(name, imports, body):
    source = ["import " + dep for dep in imports] + ["", "namespace "+NAMESPACE,
        "open FourTermInterval FourTermInterval.ForwardCatalogue",
        "set_option maxRecDepth 65536", "set_option maxHeartbeats 0", ""] + body + ["end "+NAMESPACE, ""]
    (build / (name + ".lean")).write_text("\n".join(source), encoding="utf-8", newline="\n")
    stock.kernel(build, name)


def balanced(values, join):
    if len(values) == 1:
        return values[0]
    middle = len(values)//2
    return join(balanced(values[:middle],join),balanced(values[middle:],join))


def values(xs):
    return balanced(xs, lambda a,b: f"({a} ++ {b})")


def proofs(xs):
    return balanced(xs, lambda a,b: f"(CatalogueRouting.append {a} {b})")


def numeric(i):
    section = ranges[i]
    data = ordered[section["first"]:section["stop"]]
    label = f"Numeric{i:02}"
    lines = ["namespace "+label]
    bst_source(lines,data)
    # The literal is byte-for-byte the vector constructed by the geometric producer's
    # assemble(..., masks=...) call; equality to the search tree is a Lean obligation.
    lines += [f"def original : List Nat := {data}",
              "def index : Index := Index.leaf catalogue original (by decide +kernel)",
              "end "+label]
    name = "CatalogueRoute"+label
    emit(name, ["CatalogueRouting"], lines)
    return name


with ThreadPoolExecutor(max_workers=2) as pool:
    numeric_modules = list(pool.map(numeric,range(len(ranges))))


def fork(lo,hi):
    if lo+1 == hi:
        return f"Numeric{lo:02}.index"
    mid = (lo+hi)//2
    cut = ordered[ranges[mid]["first"]]
    return f"(Index.fork {cut} {fork(lo,mid)} {fork(mid,hi)})"


bank = "CatalogueRouteBank"
emit(bank, numeric_modules, ["def bank : Index := "+fork(0,len(ranges))])


def prefix_range(i):
    lo,hi = plan["ranges"][i]
    name = f"CatalogueRouteInitial{i:02}"
    lines, labels = [], []
    for k in range(lo,hi):
        label = f"Initial{k:04}"
        labels.append(label)
        lines.append("namespace "+label)
        # Use the original generator of the membership producer: its 'words'
        # is an inorder traversal, even for a nonempty singleton tree.
        bst_source(lines,buckets[k])
        lines += ["theorem included : Included bank words := of_lookup bank words (by decide +kernel)",
                  "end "+label]
    label = f"Fibre{i:02}"
    lines += ["namespace "+label,
              "def words : List Nat := "+values([p+".words" for p in labels]),
              "theorem included : Included bank words := "+proofs([p+".included" for p in labels]),
              "end "+label]
    emit(name,[bank],lines)
    return name


with ThreadPoolExecutor(max_workers=2) as pool:
    fibres = list(pool.map(prefix_range,range(len(plan["ranges"]))))
root = "CatalogueRouteComplete"
labels = [f"Fibre{i:02}" for i in range(len(fibres))]
emit(root,fibres,["def censusOrder : List Nat := "+values([p+".words" for p in labels]),
    "theorem numeric_member : Included bank censusOrder := "+proofs([p+".included" for p in labels]),
    "theorem transfer {P : Nat → Prop} (geometric : ∀ w ∈ bank.words, P w) :",
    "    ∀ w ∈ censusOrder, P w := fun w member => geometric w (numeric_member w member)"])
audit = stock.audit(build,"AuditCatalogueRoute",
    [(root,NAMESPACE+"."+n) for n in ("numeric_member","transfer")])
receipt = dict(worker=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],
    compiler=version,command=sys.argv,profiles=len(ordered),initial_classes=len(buckets),
    numeric_ranges=len(ranges),census_ranges=len(fibres),physical_sha256=sha256(raw).hexdigest(),
    axioms=audit,source_modules=len(numeric_modules)+len(fibres)+3,exit_status=0,
    scope="Reindexing only. The 45-site membership and 90-site geometric proofs are separate inputs.")
(build / "catalogue-routing.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt),flush=True)
