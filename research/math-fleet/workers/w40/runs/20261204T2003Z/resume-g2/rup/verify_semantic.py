"""Compile ordinary coloring theorems from an extracted RUP forest, keeping auditable receipts."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

from semantic_modular import generate


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compile_module(lean, build, module):
    cmd=[str(lean),"-j1","-s","131072","-o",module+".olean",module+".lean"]
    begin=time.monotonic()
    env=dict(os.environ,LEAN_PATH=str(build)+os.pathsep+os.environ.get("LEAN_PATH",""))
    result=subprocess.run(cmd,cwd=build,env=env,text=True,capture_output=True)
    return dict(command=cmd,elapsed_seconds=round(time.monotonic()-begin,3),
                exit_code=result.returncode,stdout=result.stdout,stderr=result.stderr)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree",type=Path)
    parser.add_argument("lean",type=Path)
    parser.add_argument("build",type=Path)
    parser.add_argument("receipts",type=Path)
    parser.add_argument("--jobs",type=int,default=1)
    parser.add_argument("--node",action="append",default=[])
    args=parser.parse_args()
    build=args.build.resolve(); build.mkdir(parents=True,exist_ok=True)
    rec=args.receipts.resolve(); rec.mkdir(parents=True,exist_ok=True)
    lean=args.lean.resolve(); tree=args.tree.resolve()
    version=subprocess.check_output([str(lean),"--version"],text=True).strip()
    base=build/"W40SemanticBase.lean"
    subprocess.run(["python3",str(Path(__file__).with_name("semantic_base.py")),str(base)],check=True)
    base_olean=build/"W40SemanticBase.olean"
    base_receipt=rec/"base.json"
    old=json.loads(base_receipt.read_text()) if base_receipt.exists() else {}
    if not (old.get("exit_code")==0 and old.get("source_sha256")==sha(base) and
            old.get("lean_version")==version and base_olean.is_file() and
            old.get("olean_sha256")==sha(base_olean)):
        check=compile_module(lean,build,"W40SemanticBase")
        check.update(lean_version=version,source_sha256=sha(base))
        if check["exit_code"]==0:check["olean_sha256"]=sha(base_olean)
        base_receipt.write_text(json.dumps(check,indent=2)+"\n")
        if check["exit_code"]!=0:raise SystemExit("Shared semantics failed; see "+str(base_receipt))
    nodes=json.loads((tree/"TREE.json").read_text())["nodes"]
    targets=sorted((n for n,v in nodes.items() if v["status"]=="solved" and
                    (not args.node or n in args.node)),
                   key=lambda n:(tree/(n+"-core.lrat")).stat().st_size)
    if args.node and set(targets)!=set(args.node):raise SystemExit("Unknown or unsolved requested node")

    def run(n):
        module="W40Leaf"+n
        source=build/(module+".lean")
        generate(tree,n,source)
        receipt=rec/(n+".json")
        old=json.loads(receipt.read_text()) if receipt.exists() else {}
        out=build/(module+".olean")
        if (old.get("exit_code")==0 and old.get("generated_sha256")==sha(source)
                and old.get("base_olean_sha256")==sha(base_olean) and out.is_file()
                and old.get("olean_sha256")==sha(out)):return
        check=compile_module(lean,build,module)
        check.update(lean_version=version,node=n,canonical_case=nodes[n]["canonical_case"],
                     cnf_sha256=sha(tree/(n+"-core.cnf")),lrat_sha256=sha(tree/(n+"-core.lrat")),
                     mapping_sha256=sha(tree/(n+"-core-mapping.json")),generated_sha256=sha(source),
                     generated_bytes=source.stat().st_size,base_olean_sha256=sha(base_olean))
        if check["exit_code"]==0:
            audit=f"'W40LeafSemantic.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if audit not in check["stdout"] or "sorryAx" in check["stdout"]:raise ValueError(check)
            check["olean_sha256"]=sha(out)
        receipt.write_text(json.dumps(check,indent=2)+"\n")
        print(n,check["exit_code"],check["elapsed_seconds"],flush=True)
        if check["exit_code"]!=0:raise RuntimeError(n+" failed; see "+str(receipt))

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(run,targets))
