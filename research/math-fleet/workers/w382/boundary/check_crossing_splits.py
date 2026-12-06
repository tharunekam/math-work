"""Compose the two current masked catalogues with the 512 immutable projected proofs."""
from hashlib import sha256
from io import BytesIO
import json
import os
from pathlib import Path, PurePosixPath
import subprocess
import sys
from zipfile import ZipFile

from masked_partition_project import HERE, fold, prepare

build,prior,exe = (Path(a).resolve() for a in sys.argv[1:4])
population = int(sys.argv[4])
assert population in (21,22)
cap = 40-population
space = f"Erdos142Interval90.Boundary.CrossingSplit.P{population}"
stock,version,_,_,_ = prepare(build,prior,exe,"TemplateCuts",space)
published = json.loads((HERE.parent/"checker/maximal-masked-partitions-original.json").read_bytes())
delivery = published["populations"][str(population)]
assert delivery["exit_status"] == 0 and delivery["compiler"] == version
archive = delivery["artifact"]
packet = subprocess.check_output(["gh","api",f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/{archive['id']}/zip"])
assert len(packet)==archive["bytes"] and "sha256:"+sha256(packet).hexdigest()==archive["digest"]
with ZipFile(BytesIO(packet)) as zipped:
    restored = set()
    for path in zipped.namelist():
        name = PurePosixPath(path).name
        if not (name.startswith(f"PhysicalMaskedMaximal{population}") and name.endswith((".lean",".olean"))
                or name=="masked-partition-receipt.json"):
            continue
        assert name not in restored
        restored.add(name)
        (build/name).write_bytes(zipped.read(path))
    assert f"PhysicalMaskedMaximal{population}Complete.olean" in restored
current = json.loads((build/"masked-partition-receipt.json").read_bytes())
assert current["compiler"] == version and current["worker"] == published["worker"] and int(current["run"]) == published["run"]
assert current["population"] == population and current["cap"] == cap and current["exit_status"] == 0
raw = json.loads((HERE/"pruned-projections.json").read_bytes())[str(population)]
assert len(raw)==256 and all(r["threshold"]==cap+1 for r in raw)
report = json.loads((HERE.parent/"checker/projected-pruning-512.json").read_bytes())
producer = "f254d718e68ae43d162778dd258c7208094ed0ac"
assert report["run"] == 47643682471 and len(report["artifacts"]) == 8
geometric = "Erdos142Interval90.Boundary.ProjectedPruning.Data."
masked = f"Erdos142Interval90.MaskedTemplate.Pop{population}"
root = f"CrossingCatalogues{population}"
group_names = []
seen = set()


def emit(name, deps, body):
    header=["import "+dep for dep in deps]+["","namespace "+space,
        "open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.Boundary",
        "open Erdos142Interval90.MaskedTemplate Erdos142Interval90.Boundary.CrossingSplit",
        "set_option maxRecDepth 65536","set_option maxHeartbeats 0",""]
    (build/(name+".lean")).write_text("\n".join(header+body+["end "+space,""]),
                                     encoding="utf-8",newline="\n")
    stock.kernel(build,name)


for section in range(8):
    archive = next(v for v in report["artifacts"] if v["name"]==f"pruned-projections-{section}-{producer}")
    packet = subprocess.check_output(["gh","api",f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/artifacts/{archive['id']}/zip"])
    assert len(packet)==archive["bytes"] and "sha256:"+sha256(packet).hexdigest()==archive["digest"]
    subset = raw[32*section:32*(section+1)]
    modules = [f"ProjectedT{cap+1}A{row['early']}" for row in subset]
    with ZipFile(BytesIO(packet)) as zipped:
        paths = {}
        for path in zipped.namelist():
            if path.endswith("/"):
                continue
            name=PurePosixPath(path).name
            if name.endswith((".lean",".olean")) or name=="pruned-projection.receipt.json":
                assert name not in paths
                paths[name]=path
        original = json.loads(zipped.read(paths["pruned-projection.receipt.json"]))
        assert original["worker"]==producer and original["compiler"]==version and original["exit_status"]==0
        assert int(original["mode"])==section and int(original["run"])==report["run"]
        def restore(module):
            if module=="Std" or module in seen:
                return
            seen.add(module)
            source=build/(module+".lean")
            data=zipped.read(paths[source.name])
            if source.exists():
                assert source.read_bytes()==data, source.name
            else:
                source.write_bytes(data)
            for dep in stock.imports(source):
                restore(dep)
            obj=source.with_suffix(".olean")
            if not obj.exists():
                obj.write_bytes(zipped.read(paths[obj.name]))
        for module in modules:
            assert geometric+module+".right_upper" in original["axioms"]
            restore(module)
    name=root+f"Slice{section}"
    rows = [f"[({row['early']},0)]" for row in subset]
    facts = [f"(CrossingSplit.singleton {geometric}{m}.right_upper)" for m in modules]
    joined = lambda a,b:f"(Erdos142Interval90.MaskedTemplate.join {a} {b})"
    emit(name,["CrossingSplit",*modules],[
        f"def rows{section} : List Entry := "+fold(rows,lambda a,b:f"({a} ++ {b})"),
        f"theorem checked{section} : Certified {cap} rows{section} := "+fold(facts,joined)])
    group_names.append(name)

masked_module = f"PhysicalMaskedMaximal{population}Complete"
names = [f"rows{i}" for i in range(8)] + [masked+".rows"]
facts = [f"checked{i}" for i in range(8)] + [masked+".checked"]
emit(root,[*group_names,masked_module],["def rows : List Entry := "+fold(names,lambda a,b:f"({a} ++ {b})"),
    f"theorem known : Certified {cap} rows := "+fold(facts,joined),
    "theorem bound {s : Nat → Bool} (free : Free s 90)",
    f"    (density : count s 0 45 ≤ {population}) (accepted : covered rows (mask s 0 45) = true) :",
    "    count s 0 90 ≤ 40 := by","  have upper := table_upper known free accepted","  omega"])

data=json.loads((HERE/"matrix/central-compatibility/crossing-split.json").read_bytes())
summary=next(r for r in data["integer_replay"] if r["population"]==population)
assert sum(summary["histogram"])=={21:8281508,22:265779}[population]
fixtures = [r for group in summary["fixtures"] for r in group]
assert len(fixtures)==24 and len({r["left"] for r in fixtures})==24
examples = []
for i,record in enumerate(fixtures):
    w,p=record["left"],record["pivot"]
    assert w.bit_count()==population and p<22
    label=f"case{i:02}"
    examples += [f"private theorem vote{i:02} : atPivot rows {w} {p} = true := by decide +kernel",
        f"theorem {label} {{s : Nat → Bool}} (free : Free s 90) (origin : mask s 0 45 = {w}) : count s 0 90 ≤ 40 :=",
        f"  exact_left known free origin (by decide : {p} < 22) vote{i:02} (by decide +kernel)"]
fixture_module=root+"Examples"
emit(fixture_module,[root],examples)
from check_template_cuts import emit_trees
tree_facts, tree_counts = emit_trees(HERE, population, raw, masked, root, emit)
axioms=stock.audit(build,"Audit"+root,[(root,space+"."+n) for n in ("known","bound")]
    + [(fixture_module,space+f".case{i:02}") for i in range(len(fixtures))]
    + [(module,space+"."+decl) for module,decl in tree_facts])
receipt=dict(worker=os.environ["GITHUB_SHA"],run=os.environ["GITHUB_RUN_ID"],compiler=version,
    command=sys.argv,population=population,cap=cap,projected=256,masked=current["maximal_masks"],
    one_pivot_fixtures=len(fixtures),multi_crossing=tree_counts,native_outcomes=summary["histogram"],
    native_full_population_verified_in_kernel=False,axioms=axioms,exit_status=0)
(build/"crossing-split-receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
print(json.dumps(receipt),flush=True)
