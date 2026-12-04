"""Split a generated geometric module into kernel-checked imports with bounded source sizes.

The leaf theorem, its proof, and the dependency declarations are preserved. Each
block is a real Lean module checked separately; keep all resulting oleans when
linking the root. This is for research replay under memory pressure.
"""
from pathlib import Path
import argparse
import json
import re
import subprocess
from verify_semantic import compile_module, sha


def chunks(items, budget):
    current=[];size=0
    for item in items:
        if current and size+len(item)>budget:
            yield current
            current=[];size=0
        current.append(item);size+=len(item)
    if current:yield current


def partition(source, node, build, budget):
    text=source.read_text()
    inner="Proof_"+node
    head, remainder=text.split("namespace "+inner+"\n",1)
    before,after=remainder.split("section\n",1)
    varline,inclusion,after=after.split("\n",2)
    proofs,suffix=after.split("\nend\nend "+inner+"\n",1)
    header="namespace W40LeafSemantic\nopen W40Rules W40Atoms W40Coloring\n"
    options="set_option maxRecDepth 100000\nset_option maxHeartbeats 0\n"
    if not head.startswith("import W40SemanticBase\n") or not suffix.startswith(f"theorem {node} "):
        raise ValueError("Unexpected module structure")
    if not varline.startswith("variable ") or inclusion!="include h hp hn hu":
        raise ValueError("Unexpected semantic parameters")
    groups=[(False,items) for items in chunks(before.splitlines(keepends=True),budget)]
    inferences=re.split(r"(?m)(?=^theorem c[0-9]+ : )",proofs+"\n")
    groups.extend((True,items) for items in chunks([p for p in inferences if p],budget))
    base="W40SemanticBase"; names=[]
    for ordinal,(isproof,body) in enumerate(groups):
        name=f"W40Leaf{node}Part{ordinal:03d}"
        s=f"import {base}\n"+options+header+"namespace "+inner+"\n"
        if isproof:s+="section\n"+varline+"\n"+inclusion+"\n"
        s+="".join(body)
        if isproof:s+="end\n"
        s+=f"end {inner}\nend W40LeafSemantic\n"
        (build/(name+".lean")).write_text(s)
        names.append(name);base=name
    final="W40Leaf"+node
    (build/(final+".lean")).write_text("import "+base+"\n"+options+header+suffix)
    return names+[final]


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("source",type=Path,help="Generated complete semantic module, separate from output directory")
    p.add_argument("node");p.add_argument("build",type=Path,help="Contains W40SemanticBase.olean")
    p.add_argument("lean",type=Path);p.add_argument("--budget",type=int,default=100000)
    p.add_argument("--tree",type=Path,help="Original split-tree, required with --receipts")
    p.add_argument("--receipts",type=Path,help="Also emit a checked receipt for the full tree linker")
    a=p.parse_args()
    if a.receipts and not a.tree:p.error("--receipts requires --tree")
    build=a.build.resolve(); lean=a.lean.resolve()
    if a.source.resolve()==build/("W40Leaf"+a.node+".lean"):
        raise SystemExit("Put the unpartitioned input in a separate folder")
    modules=partition(a.source,a.node,build,a.budget)
    report={"input_sha256":sha(a.source),"bound_source_characters":a.budget,
            "base_olean_sha256":sha(build/"W40SemanticBase.olean"),"modules":[]}
    report_path=build/("chunked-"+a.node+".json")
    version=subprocess.check_output([str(lean),"--version"],text=True).strip()
    old=json.loads(report_path.read_text()) if report_path.exists() else {}
    known={r["module"]:r for r in old.get("modules",[]) if r.get("exit_code")==0}
    report["lean_version"]=version
    dependency_hash=report["base_olean_sha256"]
    for name in modules:
        src=sha(build/(name+".lean"));ofile=build/(name+".olean")
        prior=known.get(name,{})
        if (old.get("lean_version")==version and prior.get("source_sha256")==src and
                prior.get("dependency_olean_sha256")==dependency_hash and ofile.is_file() and
                prior.get("olean_sha256")==sha(ofile)):
            row=prior
        else:
            row=compile_module(lean,build,name)
        row["dependency_olean_sha256"]=dependency_hash
        row.update(module=name,source_sha256=sha(build/(name+".lean")))
        if row["exit_code"]==0:
            row["olean_sha256"]=sha(build/(name+".olean"))
            dependency_hash=row["olean_sha256"]
        report["modules"].append(row)
        (build/("chunked-"+a.node+".json")).write_text(json.dumps(report,indent=2)+"\n")
        print(name,row["exit_code"],row["elapsed_seconds"],flush=True)
        if row["exit_code"]!=0:raise SystemExit(1)
    if a.receipts:
        n=a.node
        audit=f"'W40LeafSemantic.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        row=report["modules"][-1]
        if audit not in row["stdout"] or "sorryAx" in row["stdout"]:raise ValueError(row)
        summary=dict(row,generated_sha256=row["source_sha256"],base_olean_sha256=report["base_olean_sha256"],
                     original_generated_sha256=report["input_sha256"],lean_version=version,node=n,
                     cnf_sha256=sha(a.tree/(n+"-core.cnf")),lrat_sha256=sha(a.tree/(n+"-core.lrat")),
                     mapping_sha256=sha(a.tree/(n+"-core-mapping.json")),chunks=report["modules"])
        a.receipts.mkdir(exist_ok=True,parents=True)
        (a.receipts/(n+".json")).write_text(json.dumps(summary,indent=2)+"\n")
