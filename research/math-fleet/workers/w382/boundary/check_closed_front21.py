"""Prove the size-40 inequality on complete nonempty twelve-bit population-21 classes."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path, PurePosixPath
import subprocess
import sys
from zipfile import ZipFile

from masked_partition_project import HERE, prepare
from forward_tables import render_tables
from check_front_deletions import prove_deletions

build, prior, exe = (Path(value).resolve() for value in sys.argv[1:4])
space = "Erdos142Interval90.Boundary.Front21.Data"
stock, version, caps, _, _ = prepare(build, prior, exe, "ClosedFront21", space)
classes = json.loads((HERE/"closed-front21.json").read_bytes())
assert len(classes) == len({r["key"] for r in classes}) == 114
assert sum(r["count"] for r in classes) == 480
targets = {a for row in classes for _,a in row["words"] if a is not None}
seeds = json.loads((HERE/"pruned-projections.json").read_bytes())["21"]
report = json.loads((HERE.parent/"checker/projected-pruning-512.json").read_bytes())
producer = "f254d718e68ae43d162778dd258c7208094ed0ac"
assert report["run"] == 47643682471 and len(report["artifacts"]) == 8
assert targets <= {row["early"] for row in seeds if row["threshold"]==20}
assert len(targets) == 72
restored = set()
for section in range(8):
    masks = targets.intersection(row["early"] for row in seeds[32*section:32*(section+1)])
    if not masks:
        continue
    artifact = next(r for r in report["artifacts"] if r["name"]==f"pruned-projections-{section}-{producer}")
    zip_bytes = subprocess.check_output(["gh","api",
        f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/{artifact['id']}/zip"])
    assert len(zip_bytes)==artifact["bytes"] and "sha256:"+sha256(zip_bytes).hexdigest()==artifact["digest"]
    with ZipFile(BytesIO(zip_bytes)) as zipped:
        paths={}
        for path in zipped.namelist():
            name=PurePosixPath(path).name
            if name.endswith((".lean",".olean")) or name=="pruned-projection.receipt.json":
                assert name not in paths
                paths[name]=path
        receipt=json.loads(zipped.read(paths["pruned-projection.receipt.json"]))
        assert receipt["worker"]==producer and receipt["compiler"]==version and receipt["exit_status"]==0
        assert int(receipt["mode"])==section and int(receipt["run"])==report["run"]
        def restore(module):
            if module=="Std" or module in restored:
                return
            restored.add(module)
            source=build/(module+".lean")
            original=zipped.read(paths[source.name])
            if source.exists():
                assert source.read_bytes()==original, source.name
            else:
                source.write_bytes(original)
            for dep in stock.imports(source):
                restore(dep)
            obj=source.with_suffix(".olean")
            if not obj.exists():
                obj.write_bytes(zipped.read(paths[obj.name]))
        for available in masks:
            module=f"ProjectedT20A{available}"
            assert f"Erdos142Interval90.Boundary.ProjectedPruning.Data.{module}.full_upper" in receipt["axioms"]
            restore(module)

def emit(name, imports, lines):
    header=["import "+dep for dep in imports]+["","namespace "+space,
        "open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema",
        "open FourTermInterval.AvailabilityCatalogue Erdos142Interval90.Boundary",
        "open Erdos142Interval90.Boundary.Front21",
        "set_option maxRecDepth 65536","set_option maxHeartbeats 0",""]
    (build/(name+".lean")).write_text("\n".join(header+lines+["end "+space,""]),
                                     encoding="utf-8",newline="\n")
    stock.kernel(build,name)

base="ClosedFront21Data"
emit(base,["ClosedFront21","ForwardCap44","MaskCapacity20Complete"],[
    *render_tables(45,caps),
    "abbrev cap20 := FourTermInterval.MaskCapacity.Table20.cap",
    "def score (j n b : Nat) : Nat := min (fastCap n)",
    "  (min (tileScore cap20 false j n b) (tileScore cap20 true j n b))",
    "theorem score_valid : ValidScore 45 score := by",
    "  have basic : ValidScore 45 (fun _ n _ => fastCap n) := by",
    "    simpa only [fastCap_eq] using (capacity_valid (width := 45) ForwardCap44.all)",
    "  have oracle := FourTermInterval.MaskCapacity.Table20.upper",
    "  exact min_valid basic (min_valid (tileScore_valid oracle false) (tileScore_valid oracle true))"])

deletion_root, deletion_masks, deletion_replay = prove_deletions(build,stock)
assert sorted(w for row in classes for w,a in row["words"] if a is None)==deletion_masks

def first_bans(key):
    result=0
    for third in range(12):
        for step in range(1,third//2+1):
            triple=sum(1<<(third-k*step) for k in range(3))
            if triple & key == triple:
                result |= 1<<(third+step)
    return result

def compile_class(row):
    key, pairs = row["key"], row["words"]
    assert pairs and len(pairs)==row["count"]==len({w for w,_ in pairs})
    assert all(w%4096==key and w.bit_count()==21 for w,_ in pairs)
    module=f"ClosedFront21Key{key:04}"
    pred=f"front{key:04}"
    clause=" ∨ ".join(f"w = {w}" for w,_ in pairs)
    lines=[f"def {pred} (w : Nat) := decide ({clause})",
        f"theorem closed{key:04} : Closed {key} := by",
        f"  apply Front21.close (need := {21-key.bit_count()}) (banned := {first_bans(key)}) (accept := {pred})",
        "    score_valid rows (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)",
        "  intro s free size accept",
        f"  have member := of_decide_eq_true (show decide ({clause.replace('w =','mask s 0 45 =')}) = true from accept)",
        "  rcases member with "+" | ".join("same" for _ in pairs)]
    for _,available in pairs:
        if available is None:
            lines += [f"  · apply Erdos142Interval90.AdjacentHalves.{deletion_root}.upper free",
                      "    rw [same]", "    decide +kernel"]
        else:
            lines += [f"  · apply ProjectedPruning.Data.ProjectedT20A{available}.full_upper free (by omega)",
                      "    rw [same]", "    decide +kernel"]
    deps=[f"ProjectedT20A{mask}" for mask in sorted({a for _,a in pairs if a is not None})]
    if any(a is None for _,a in pairs):
        deps.append(deletion_root)
    emit(module,[base,*deps],lines)
    return module
with ThreadPoolExecutor(max_workers=2) as pool:
    modules=list(pool.map(compile_class,classes))
keys=[r["key"] for r in classes]
root="ClosedFront21Complete"
emit(root,modules,["def keys : List Nat := "+str(keys),
    "theorem cardinality : keys.length = 114 := rfl",
    "theorem full_upper {key : Nat} (included : key ∈ keys) : Closed key := by",
    "  simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at included",
    "  rcases included with "+" | ".join("same" for _ in keys)]
    + [f"  · subst key; exact closed{key:04}" for key in keys])
axioms=stock.audit(build,"AuditClosedFront21",[(root,space+"."+d) for d in ("cardinality","full_upper")]
    +[(deletion_root,"Erdos142Interval90.AdjacentHalves."+deletion_root+".upper")])
result=dict(worker=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],compiler=version,
    command=sys.argv,initial_classes=len(keys),physical_words=480,deleted_physical_replay=deletion_replay,distinct_projected_bounds=len(targets),
    checker_inputs_sha256=sha256((HERE/"closed-front21.json").read_bytes()).hexdigest(),
    axioms=axioms,exit_status=0)
(build/"closed-front21-receipt.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps(result),flush=True)
