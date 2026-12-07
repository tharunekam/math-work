"""Replay the rank-five rectangular proof data with the Python standard library."""
import argparse
import ast
from functools import reduce
import hashlib
import json
from math import prod
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from verify_rank5_boxes import I, check_cover, offsets, recalculate

HERE = Path(__file__).resolve().parent
APPROVED = {"propext", "Classical.choice", "Quot.sound"}


def scalar_expressions():
    cells = [(0, 0)] + [(i, j) for i in range(1, 6) for j in range(i + 1)]
    steps = {}
    def add(a, b): return f"({a}+{b})"
    def sub(a, b): return f"({a}-{b})"
    def mul(a, b): return f"({a}*{b})"
    def name(prefix, cell): return f"{prefix}{cell[0]}{cell[1]}"
    for i in range(1, 6):
        steps[f"h{i}"] = sub("n", 5-i)
    for i,j in cells[1:]:
        h = f"h{i}"
        steps[f"d{i}{j}"] = h if i == j else sub(mul(sub("m",j),h),mul(i-j,"z"))
    steps["n00"] = "1"
    for pos,(i,j) in enumerate(cells[1:],1):
        h = f"h{i}"
        if i == j:
            edges = [((i,j-1),"z"), ((i-1,j-1),h)]
        else:
            edges = [((i-1,j),h)]
            if j:
                edges += [((i,j-1),mul(mul(i-j+1,sub("m",j)),"z")),
                          ((i-1,j-1),mul(sub("m",j),h))]
        terms = []
        for previous, coefficient in edges:
            segment = [name("d",u) for u in cells[cells.index(previous)+1:pos]]
            gap = reduce(mul,segment) if segment else "1"
            terms.append(mul(mul(coefficient,gap),name("n",previous)))
        steps[f"n{i}{j}"] = reduce(add,terms)
    return steps


def evaluate_tree(node):
    if isinstance(node,ast.Name):
        return lambda env: env[node.id]
    if isinstance(node,ast.Constant) and type(node.value) is int:
        return lambda env: node.value
    assert isinstance(node,ast.BinOp)
    left, right = evaluate_tree(node.left), evaluate_tree(node.right)
    if isinstance(node.op,ast.Add): return lambda env: left(env)+right(env)
    if isinstance(node.op,ast.Sub): return lambda env: left(env)-right(env)
    assert isinstance(node.op,ast.Mult)
    return lambda env: left(env)*right(env)


def read_circuit(lean):
    expected=scalar_expressions()
    definitions=(lean/"RankFiveEquationCircuit.lean").read_text().split("theorem map_node_",1)[0]
    nodes=re.findall(r"def node_([hdn]\d+)[^\n]*\n  ([^\n]+)", definitions)
    assert [name for name,_ in nodes] == list(expected) and len(nodes)==46
    program=[]
    for name,text in nodes:
        body=re.sub(r"\(node_([hdn]\d+) m n z\)",r"\1",text)
        tree=ast.parse(body,mode="eval")
        assert ast.dump(tree)==ast.dump(ast.parse(expected[name],mode="eval"))
        program.append((name,evaluate_tree(tree.body)))
    return program


def check_numbers(lean):
    patches=json.loads((HERE/"rank5-boxes.json").read_text())
    check_cover(patches)
    coeff=offsets()
    margins=[recalculate(coeff,p)[1] for p in patches]
    assert margins==json.loads((HERE/"box-margins.json").read_text())["patches"]
    assert sum(p["rows"] for p in margins)==605
    subprocess.run([sys.executable,"-B",str(HERE/"generate_lean_data.py"),"--lean-dir",str(lean)],check=True)
    src=(lean/"RankFiveDirectGridBase.lean").read_text()
    def array(name):
        raw=src.split(f"def {name} : Tensor :=",1)[1].split("\ndef ",1)[0]
        return ast.literal_eval(raw.strip().replace("#[","["))
    y=array("partialY")
    xy=array("partialXY")
    assert y==[[[sum(coeff[i,j][k]*n**j for j in I) for k in I] for i in I] for n in range(21)]
    assert xy==[[[sum(y[n][i][k]*m**i for i in I) for k in I] for n in range(21)] for m in range(16)]
    program=read_circuit(lean)
    for M in range(16):
        for N in range(21):
            m,n=M+5,N+5
            q=m*n
            horizon=prod(n-j for j in range(5))
            for t in range(16):
                env={"m":m,"n":n,"z":q*t}
                for key,eval_node in program:
                    env[key]=eval_node(env)
                assert 5**10*env["n55"]==horizon*q**5*sum(x*(5*t)**k for k,x in enumerate(xy[M][N]))
    print("Checked 1,331 interpolation values, 605 strict disk inequalities, 46 ordered recurrence nodes, 6,237 partial Horner entries, and all 5,376 direct identities.")


def source_checks(lean,manifest):
    known=set()
    for row in manifest["modules"]:
        name=row["module"]
        assert name not in known
        raw=(lean/(name+".lean")).read_bytes()
        assert hashlib.sha256(raw).hexdigest()==row["sha256"], name
        for imported in re.findall(r"^import ([\w.]+)",raw.decode(),re.M):
            assert imported in known or imported.split(".")[0] in {"Mathlib","Lean","Std","Batteries"}, (name,imported)
        known.add(name)
    assert len(known)==41
    print("All 41 source checksums and all local import edges match.")


def receipts(root,manifest):
    expected={s["module"]:s for s in manifest["modules"]}
    for filename,size in [("rank-five-full-equation-lean-receipt.json",39),("rank-five-physical-rectangle-lean-receipt.json",41)]:
        r=json.loads((root/filename).read_text())
        assert r["result"]=="standalone_compile_and_axiom_checks_passed"
        assert r["lean_commit"]==manifest["lean_commit"] and r["mathlib_commit"]==manifest["mathlib"]
        rows={Path(m["path"]).stem:m for m in r["modules"]}
        for module in list(expected)[:size]:
            row=rows[module]
            assert row["compile_exit"]==0 and row["sha256"]==expected[module]["sha256"]
            for decl in expected[module]["audit"]:
                verdict=row["declarations"][decl]
                assert verdict["audit_exit"]==0 and set(verdict["axioms"])<=APPROVED
        print(f"Verified {filename}, GitHub Actions run {r['run_id']}.")


def replay_lean(lean,manifest):
    version=subprocess.check_output(["lean","--version"],text=True)
    assert manifest["lean_commit"] in version
    assert hashlib.sha256(Path("lake-manifest.json").read_bytes()).hexdigest()==manifest["lake_manifest_sha256"]
    assert subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip()==manifest["formal_conjectures"]
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        env={**os.environ,"LEAN_PATH":str(work)+os.pathsep+os.environ.get("LEAN_PATH","")}
        for spec in manifest["modules"]:
            name=spec["module"]
            source=work/(name+".lean")
            shutil.copyfile(lean/(name+".lean"),source)
            subprocess.run(["lean","--root="+str(work),"-o",str(work/(name+".olean")),str(source)],env=env,check=True)
            driver=work/"RankFiveAuditDriver.lean"
            driver.write_text("import "+name+"\n"+"".join("#print axioms "+d+"\n" for d in spec["audit"]))
            out=subprocess.check_output(["lean","--root="+str(work),str(driver)],env=env,text=True)
            chunks=re.split(r"(?m)(?=^'[^'\n]+' (?:depends on axioms:|does not depend on any axioms))",out)
            assert not chunks[0].strip() and len(chunks)==len(spec["audit"])+1
            for decl,chunk in zip(spec["audit"],chunks[1:]):
                line=" ".join(chunk.split())
                if line==f"'{decl}' does not depend on any axioms": continue
                deps=re.fullmatch(re.escape(f"'{decl}' depends on axioms: ")+r"\[([^\]]*)\]",line)
                assert deps and {axiom.strip() for axiom in deps[1].split(",") if axiom.strip()}<=APPROVED,(decl,line)
            print(f"Compiled and audited {name}.",flush=True)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target-root",type=Path,default=HERE.parents[1])
    parser.add_argument("--receipts",action="store_true",help="also authenticate both published checker receipts against the closure")
    parser.add_argument("--lean",action="store_true",help="also compile and audit all 41 sources; run inside the pinned formal-conjectures Lake environment")
    args=parser.parse_args()
    root=args.target_root.resolve()
    lean=root/"lean"
    manifest=json.loads((HERE/"source-closure.json").read_text())
    source_checks(lean,manifest)
    check_numbers(lean)
    if args.receipts: receipts(root,manifest)
    if args.lean: replay_lean(lean,manifest)
