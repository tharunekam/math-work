"""Build and verify disjoint pieces of the exact finite geometric implication."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

SHARDS = 16

def hash_file(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def invoke_lean(work, name, logdir):
    started = time.monotonic()
    cmd = ["lean", "-j1", "-o", name + ".olean", name + ".lean"]
    source = work / (name + ".lean")
    with (logdir / (name + ".log")).open("w") as log:
        result = subprocess.run(cmd, cwd=work, stdout=log, stderr=subprocess.STDOUT,
                                env={**os.environ, "LEAN_PATH": str(work.resolve())}, timeout=480)
    logtext=(logdir / (name+".log")).read_text()
    if result.returncode or "sorryAx" in logtext or "declaration uses `sorry`" in logtext:
        raise RuntimeError(f"{name} failed: {logtext[-4000:]}")
    return {"module": name, "command": cmd, "exit": result.returncode,
            "seconds": round(time.monotonic() - started, 3), "source_sha256": hash_file(source),
            "olean_sha256": hash_file(work / (name + ".olean"))}

def prepare(worker, work, semantic_base):
    sys.path.insert(0, str(worker.resolve()))
    sys.path.insert(0, str((worker / "replay").resolve()))
    from generate import generate
    from geometric_cnf import instance
    work.mkdir(parents=True,exist_ok=True)
    logdir=work / "receipts"
    logdir.mkdir(exist_ok=True)
    shutil.copyfile(worker/"Rup.lean", work/"Rup.lean")
    shutil.copyfile(semantic_base,work/"W40SemanticBase.lean")
    vs, rows = instance()
    cnf = work/"geometric.cnf"
    with cnf.open("w") as f:
        print("p cnf",len(vs),len(rows),file=f)
        for _,clause in rows: print(*clause,0,file=f)
    lrat=work/"geometric.lrat"
    with (logdir/"cadical.log").open("w") as f:
        cmd=["cadical","--plain","--stabilizeonly","--lrat","--no-binary",str(cnf),str(lrat)]
        result=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT)
    if result.returncode!=20:raise RuntimeError(f"CaDiCaL exited {result.returncode}")
    all_src=work/"AllNumeric.lean"
    var,rows,base,proof,used=generate(lrat,all_src)
    assert proof[-1][1]==[]
    text=all_src.read_text()
    data,body=text.split("set_option maxRecDepth",1)
    (work/"W93Data.lean").write_text(data+"\nend W93Proof\n")
    body="set_option maxRecDepth"+body
    parts=list(re.finditer(r"set_option maxRecDepth [0-9]+ in\nset_option maxHeartbeats [0-9]+ in\n(?:def|theorem) (slice\d+) : [^\n]+\n",body))
    if not parts: raise RuntimeError("Could not identify kernel proof blocks")
    names=[]
    for i,m in enumerate(parts):
        name="W93Num"+str(i)
        (work/(name+".lean")).write_text("import W93Data\nnamespace W93Proof\n"+m[0]+"\nend W93Proof\n")
        names.append(name)
    final_body=body[parts[-1].end():]
    codes=[]
    for i in used:
        kind,*a=var[i-1]
        codes.append(256*a[0]+16*a[1]+a[2]+(4096 if kind=="auxiliary" else 0))
    geom=(worker/"replay"/"Geometry.lean.in").read_text().replace("ATOMS",",".join(map(str,codes)))
    (work/"W93Geometry.lean").write_text(geom)
    n=len(base)
    source=[]
    for a in range(0,n,96):
        b=min(n,a+96)
        name="W93Src"+str(a)
        body=f"""import W93Geometry
namespace W93Geom
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
def ck{a} : PLift (SourceSlice {a} {b}) := ⟨sourceChecked (n := {b-a}) (by decide +kernel)⟩
end W93Geom
"""
        (work/(name+".lean")).write_text(body)
        source.append((a,b,f"ck{a}.down"))
        names.append(name)
    out=["import "+name for name in names]+["namespace W93Proof",final_body,"namespace W93Geom"]
    while len(source)>1:
        nxt=[]
        for j in range(0,len(source),2):
            if j+1==len(source):nxt.append(source[j]);break
            a,m,left=source[j];m2,b,right=source[j+1];assert m==m2
            name=f"src{a}to{b}"
            out.append(f"theorem {name} : SourceSlice {a} {b} := sourceJoin {left} {right}")
            nxt.append((a,b,name))
        source=nxt
    out+= [f"theorem finiteOutcome (h : W40Coloring.Coloring) (hp : W40Coloring.Packet h) (hu : W40Rules.UnitsHold h units) : W40Coloring.Outcome h := by",
           "  apply Classical.byContradiction", "  intro hn", "  apply W93Proof.unsat (model h) (opposite h)",
           f"  exact fun j hj => sourceSound hp hn hu ({source[0][2]} j (Nat.zero_le j) hj)",
           "end W93Geom","#print axioms W93Geom.finiteOutcome"]
    (work/"W93Certified.lean").write_text("\n".join(out)+"\n")
    manifest={"modules":names,"source_commit":os.getenv("GITHUB_SHA"),"cnf_sha256":hash_file(cnf),
              "lrat_sha256":hash_file(lrat),"variables_used":len(used),"input_count":n,
              "learned_count":len(proof),"shards":SHARDS,"cadical_command":cmd,"solver_exit":20}
    (work/"manifest.json").write_text(json.dumps(manifest,indent=2)+"\n")
    logs=[invoke_lean(work,s,logdir) for s in ["Rup","W40SemanticBase","W93Data","W93Geometry"]]
    (logdir/"base.json").write_text(json.dumps(logs,indent=2)+"\n")

def verify_part(work,output,index):
    manifest=json.loads((work/"manifest.json").read_text())
    names=manifest["modules"][index::SHARDS]
    output.mkdir(parents=True,exist_ok=True)
    logs=[]
    for name in names:
        logs.append(invoke_lean(work,name,output))
        shutil.copyfile(work/(name+".olean"),output/(name+".olean"))
    (output/f"shard-{index}.json").write_text(json.dumps(logs,indent=2)+"\n")

def finish(work,products):
    manifest=json.loads((work/"manifest.json").read_text())
    reports=[]
    for i in range(SHARDS):
        reports.extend(json.loads((products/f"shard-{i}.json").read_text()))
    assert sorted(row["module"] for row in reports)==sorted(manifest["modules"])
    for row in reports:
        name=row["module"]
        obj=products/(name+".olean")
        assert hash_file(obj)==row["olean_sha256"] and hash_file(work/(name+".lean"))==row["source_sha256"]
        shutil.copyfile(obj,work/(name+".olean"))
    result=invoke_lean(work,"W93Certified",work/"receipts")
    (work/"receipts"/"complete-geometry.json").write_text(json.dumps(result,indent=2)+"\n")
    print((work/"receipts"/"W93Certified.log").read_text())

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    sub=parser.add_subparsers(dest="stage",required=True)
    a=sub.add_parser("prepare");a.add_argument("worker",type=Path);a.add_argument("work",type=Path);a.add_argument("semantic_base",type=Path)
    a=sub.add_parser("part");a.add_argument("work",type=Path);a.add_argument("output",type=Path);a.add_argument("index",type=int)
    a=sub.add_parser("finish");a.add_argument("work",type=Path);a.add_argument("products",type=Path)
    args=parser.parse_args()
    if args.stage=="prepare":prepare(args.worker,args.work,args.semantic_base)
    elif args.stage=="part":verify_part(args.work,args.output,args.index)
    else:finish(args.work,args.products)
