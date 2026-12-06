"""Regenerate and compose the order-eighteen graph certificate with its bound-parametric proof."""
import argparse
import json
from pathlib import Path
import subprocess

from check_explicit_pages import stage as regenerate
from run_native_nine import write_json
from run_packed_benchmark import axiom_audit
from unrestricted_kernel import sha, environment, compile_stages


def main(worker, mathlib, work):
    data, logs = work/"data", work/"receipts"
    data.mkdir(parents=True,exist_ok=True)
    logs.mkdir(exist_ok=True)
    cap = 18
    direct = json.loads((worker/"checker/explicit-positions.json").read_bytes())
    projected = json.loads((worker/"checker/projected-cases.json").read_bytes())
    full = json.loads((worker/"checker/explicit-final.json").read_bytes())
    comparisons = []
    for distance in range(2,10):
        orig = work / f"original{distance}"
        orig.mkdir(exist_ok=True)
        target = next(e for e in direct["targets"] if e["distance"]==distance)
        if distance==9:
            original = worker/"paired-nine/PairedNine.lean"
            numerical = worker/"explicit/ExplicitDistance9.lean"
        else:
            # stage verifies both the original certificate and the reversible explicit table.
            regenerate(worker,orig,distance,direct)
            record = json.loads((worker/"checker/paired-remaining.json").read_bytes())
            item = next(row for row in record["cases"] if row["distance"]==distance)
            original = orig/"original"/(item["module"]+".lean")
            numerical = orig/f"ExplicitDistance{distance}.lean"
        module = f"Order{cap}Distance{distance}"
        result = subprocess.check_output(["node",worker/"search/project_case.mjs",original,numerical,
            worker/"checker/explicit-positions.json",str(distance),str(cap),data/(module+".lean")])
        summary = json.loads(result)
        meta = next(row for row in projected["replayed_generations"] if row["cap"]==cap and row["distance"]==distance)
        raw = (data/(module+".lean")).read_bytes()
        if (summary["source_sha256"]!=meta["sha256"] or sha(raw)!=meta["sha256"] or len(raw)!=meta["bytes"] or
            summary["rows"]!=meta["rows"] or summary["references"]!=meta["internal_references"] or
            summary["original_sha256"]!=target["sha256"]):
            raise ValueError("changed lower-order certificate: " + module)
        comparisons.append(summary)
    if sum(row["rows"] for row in comparisons)!=12923:
        raise ValueError("incomplete order-eighteen certificate")
    write_json(logs/"projections.json",comparisons)
    print("W402_ORDER18_SOURCES " + json.dumps(comparisons,sort_keys=True),flush=True)

    structural = [row for row in full["structure"] if row["module"] not in ("MinimalTwo","EightDistances")]
    modules = [(row["module"],worker/"lean"/(row["module"]+".lean"),row["sha256"]) for row in structural]
    for name in ("BoundedMinimal","BoundedDistances"):
        checksum=projected["helper_sha256"][name]
        modules.append((name,worker/"order-caps"/(name+".lean"),checksum))
    for name in ("BitParallelReach","BitTriangle"):
        checksum=direct["compiled_graph_helper_sources"][name]
        modules.append((name,worker/"lean"/(name+".lean"),checksum))
    modules.append(("ExplicitGraphCore",worker/"explicit/ExplicitGraphCore.lean",direct["explicit_generic_source_sha256"]))
    for name,loc,checksum in modules:
        raw = loc.read_bytes()
        if sha(raw)!=checksum:
            raise ValueError("structural source differs: " + name)
        (data/(name+".lean")).write_bytes(raw)
    final = (worker/"order-caps/OrderEighteen.lean").read_bytes()
    if sha(final)!=projected["order_eighteen_final_sha256"]:
        raise ValueError("order-eighteen statement differs")
    (data/"OrderEighteen.lean").write_bytes(final)
    native={"compiler":full["kernel_compiler"],"mathlib":full["mathlib"],"canonical":full["canonical"],
            "parent_blob":full["parent_git_blob"],"rows":12923}
    env=environment(worker,mathlib,work,data,logs,native,{"base":[x[0] for x in modules]})
    stages=[[n] for n,_,_ in modules]+[[f"Order{cap}Distance{d}" for d in range(2,10)],["OrderEighteen"]]
    results=compile_stages(stages,data,logs,env)
    exports={}
    for d in range(2,10):
        n=f"Order{cap}Distance{d}"
        declaration="Erdos64BoundedCycles."+n+".complete"
        exports[declaration]=axiom_audit((logs/(n+".log")).read_text(encoding="utf-8"),declaration)
    name="W402.BoundedOrder18.complete"
    exports[name]=axiom_audit((logs/"OrderEighteen.log").read_text(encoding="utf-8"),name)
    result={"bound":cap,"rows":12923,"decl":name,"axioms":exports,"modules":results,"unrestricted_order_21":False}
    write_json(logs/"complete.json",result)
    print("W402_ORDER18_ACCEPTED " + json.dumps({"declaration":name,"rows":12923,"axioms":exports[name]}),flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for name in ("worker","mathlib","work"):
        p.add_argument(name,type=Path)
    args=p.parse_args()
    main(args.worker.resolve(),args.mathlib.resolve(),args.work.resolve())
