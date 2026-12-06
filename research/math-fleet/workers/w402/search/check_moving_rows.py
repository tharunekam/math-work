"""Reproduce the graph and check every subgraph copy using its fixed image edges."""
import argparse
import json
from pathlib import Path
import subprocess

from check_explicit_pages import digest, split_pages, stage
from check_physical_cases import native_environment
from run_native_nine import write_json
from run_packed_benchmark import axiom_audit
from unrestricted_kernel import compile_stages


def with_moving_rows(source, distance):
    def once(original, replacement):
        nonlocal source
        if source.count(original) != 1:
            raise ValueError("expected one source occurrence of " + original[:90])
        source = source.replace(original, replacement)
    once("import PackedGraphLookup\n", "import PackedGraphLookup\nimport MovingRows\n")
    once(f"pairedRow db mask {distance} 21 i (rowActions i) = true",
         f"movingRow db mask {distance} 21 i (rowActions i) = true")
    once(f"  apply maskedRow_sound db mask witness encoded {distance} 21 i\n"
         f"  apply pairedRow_sound db mask witness {distance} 21 i (rowActions i) rfl (fun _ => rfl)\n",
         f"  apply movingRow_sound db mask witness encoded {distance} 21 i (rowActions i) rfl (fun _ => rfl)\n")
    return source


def main(worker, mathlib, work, lean_bin, distance):
    data, out = work/"kernel", work/"receipts"
    data.mkdir(parents=True, exist_ok=True)
    out.mkdir(parents=True, exist_ok=True)
    positions = json.loads((worker/"checker/explicit-positions.json").read_bytes())
    packed = json.loads((worker/"checker/packed-graph-actions.json").read_bytes())
    target = next(x for x in packed["cases"] if x["distance"] == distance)
    _, original = stage(worker, data, distance, positions)
    finite = data/f"ExplicitDistance{distance}.lean"
    clustered = data/"clustered.lean"
    commands = [
        ["node", worker/"search/clustered_tables.mjs", finite, clustered,
         worker/"checker/clustered-positions.json", str(distance)],
        ["node", worker/"search/packed_graph_actions.mjs", data/"original"/f"PairedDistance{distance}.lean",
         clustered, worker/"checker/packed-graph-actions.json", str(distance), finite],
    ]
    for i, cmd in enumerate(commands):
        result = subprocess.run(cmd,capture_output=True,timeout=900)
        (out/f"reconstruction-{i}.stdout").write_bytes(result.stdout)
        (out/f"reconstruction-{i}.stderr").write_bytes(result.stderr)
        result.check_returncode()
    source = finite.read_bytes()
    if digest(source) != target["target_sha256"] or len(source) != target["target_bytes"]:
        raise ValueError("exact packed graph source differs")
    helper = (worker/packed["kernel"]).read_bytes()
    if digest(helper) != packed["kernel_sha256"]:
        raise ValueError("the adjacency decoder differs")
    (data/"PackedGraphLookup.lean").write_bytes(helper)
    manifest = json.loads((worker / "checker/moving-edge-copies.json").read_bytes())
    for item in manifest["modules"]:
        content = (worker / item["path"]).read_bytes()
        if digest(content) != item["sha256"]:
            raise ValueError("moving-edge lemma differs: " + item["module"])
        (data / (item["module"]+".lean")).write_bytes(content)
    transformed = with_moving_rows(source.decode("utf-8"), distance)
    expected = next(x for x in manifest["checked_sources"] if x["distance"] == distance)
    raw = transformed.encode("utf-8")
    if digest(raw) != expected["target_sha256"] or len(raw) != expected["target_bytes"]:
        raise ValueError("complete moving-edge checker differs")
    (data/f"MovingDistance{distance}.lean").write_bytes(raw)
    modules, pages = split_pages(transformed,distance,original)
    for name, body in modules.items():
        (data/(name+".lean")).write_bytes(body.encode("utf-8"))
    base = ["BitParallelReach","BitTriangle","ExplicitGraphCore","PackedGraphLookup","SparseBits","MovingEdgeCopies","MovingRows"]
    pins = json.loads((worker/"checker/partial-order-kernel.json").read_bytes())
    env = native_environment(worker,data,out,mathlib,lean_bin,pins,base)
    prefix = "ExplicitD"+str(distance)
    write_json(out/"source-provenance.json",{
        "target":expected, "packed_source":target, "original_source":original, "cache_inputs":base, "pages":pages,
        "numerical_audit":json.loads((out/"reconstruction-1.stdout").read_bytes())
    })
    stages = [[name] for name in [*base, prefix+"Data"]] + [pages,[prefix+"Join"]]
    for names in stages:
        for record in compile_stages([names],data,out,env):
            declarations = {
                "SparseBits": ["W402.SparseBits.singletonIndex_eq_log2", "W402.SparseBits.positions_correct", "W402.SparseBits.allBits_sound"],
                "MovingEdgeCopies": ["Erdos64BoundedCycles.movingCopy_sound"],
                "MovingRows": ["Erdos64BoundedCycles.movingAction_sound","Erdos64BoundedCycles.movingRow_sound"],
                prefix+"Join": [original["full_target"]],
            }.get(record["module"],[])
            if declarations:
                name = record["module"]
                report = (out/(name+".log")).read_text(encoding="utf-8")
                record["axioms"] = {decl: axiom_audit(report,decl) for decl in declarations}
                write_json(out/(name+".receipt.json"),record)
            print("W402_MOVING_EDGE_KERNEL "+json.dumps(record,sort_keys=True),flush=True)
    objects = {p.name:digest(p.read_bytes()) for p in data.iterdir()
               if p.suffix in (".olean",".private",".server",".ir",".ilean")}
    write_json(out/"object-files.json",objects)
    return 0


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ["worker","mathlib","work","lean_bin"]:
        p.add_argument(name,type=lambda raw:Path(raw).resolve())
    p.add_argument("distance",type=int,choices=(2,3,4,5))
    raise SystemExit(main(**vars(p.parse_args())))
