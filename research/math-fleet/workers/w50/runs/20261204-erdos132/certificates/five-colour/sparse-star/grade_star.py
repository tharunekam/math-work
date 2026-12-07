"""Emit the signed decision-tree checks in short native Lean modules."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import hashlib

HERE = Path(__file__).resolve().parent
DIGESTS = {"rooted-cases.json":"f5022a280d584db18780b14d1fd6d596a272ddae50e7342fde944231fa7bdb37","obstruction-cubes.json":"c054241f7601a9091ece6b61e9cd00b500120da77e01ecccd76f0d14fe0459f9","quota-dag.json":"252a88f2b58d3bf5f28d911fd15d72591cc3ea67d76a2c08833231ea21293c2a"}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def cells(mask, value):
    return [(j,(value//5**j)%5) for j in range(8) if mask>>j&1]

def fmt_cells(c):
    return "["+",".join("(%d,%d)"%(i,x) for i,x in c)+"]"

def emit_root(archive, out, root, weights):
    cubes = next((r["selected"] for r in archive["cubes"] if r["id"] == root), [])
    data = next(r for r in archive["dags"] if r["root"] == root)
    dag = data["table"]
    prefix = "StarBank"+str(root)
    base = "fun c => #["+ ",".join(map(str,weights)) + "][c.val]!"
    (out/(prefix+".lean")).write_text("module\nprelude\npublic import StarQuota\npublic section\nnamespace Erdos132.StarGenerated.R"+str(root)+"\nopen Erdos132.StarDecision Erdos132.StarQuota\n@[expose] def base : Mass := "+base+"\n@[expose] def bank : Array (List Cell) := #["+",\n".join(fmt_cells(cells(c["mask"],c["values"])) for c in cubes)+"]\nend Erdos132.StarGenerated.R"+str(root)+"\n")
    modules=[prefix]
    leaves=[]
    def collect(i, p, depth):
        if depth==0 or dag[i][0]!=2:
            leaves.append((i,p))
            return
        _,axis,*children=dag[i]
        for c,j in enumerate(children):collect(j,[(axis,c)]+p,depth-1)
    collect(data["rootNode"],[],3 if root == 5514 else 2)
    leafNames={}
    for k,(i,p) in enumerate(leaves):
        module="StarPart"+str(root)+"P"+str(k)
        space="Erdos132.StarGenerated.R"+str(root)+".P"+str(k)
        body=["module","prelude","public import "+prefix,"public section","namespace "+space,
              "open Erdos132.StarDecision Erdos132.StarQuota","set_option maxRecDepth 150000",
              "set_option maxHeartbeats 0"]
        visited=set()
        def name(j):return "v"+str(j)
        def emit(j):
            if j in visited:return
            visited.add(j)
            instr=dag[j]
            if instr[0]==0:val=".quota"
            elif instr[0]==1:val=".useCube "+str(instr[1])
            else:
                for child in instr[2:]:emit(child)
                val=".split "+str(instr[1])+" "+" ".join(name(v) for v in instr[2:])
            body.append("@[expose] def "+name(j)+" : Tree := "+val)
        emit(i)
        body.extend(["@[expose] def tree : Tree := "+name(i),
             "theorem checked : check bank (possible base) "+fmt_cells(p)+" tree = true := by decide +kernel",
             "end "+space,"#print axioms "+space+".checked",""])
        (out/(module+".lean")).write_text("\n".join(body))
        modules.append(module);leafNames[tuple(p)]=(space+".tree",space+".checked")
    module="StarFull"+str(root)
    space="Erdos132.StarGenerated.R"+str(root)
    body=["module","prelude",*["public import "+n for n in modules[1:]],"public section","namespace "+space,
          "open Erdos132.StarDecision Erdos132.StarQuota","set_option maxRecDepth 10000","set_option maxHeartbeats 0"]
    num=0
    def combine(j,p):
        nonlocal num
        if tuple(p) in leafNames:return leafNames[tuple(p)]
        kind,axis,*children=dag[j]
        assert kind==2
        items=[combine(q,[(axis,c)]+p) for c,q in enumerate(children)]
        nm="join"+str(num);num+=1
        body.append("@[expose] def "+nm+" : Tree := .split "+str(axis)+" "+" ".join(x for x,_ in items))
        body.append("theorem "+nm+"_checked : check bank (possible base) "+fmt_cells(p)+" "+nm+"=true := by")
        terms=["check bank (possible base) "+fmt_cells([(axis,c)]+p)+" "+x for c,(x,_) in enumerate(items)]
        combined=terms[0]
        for t in terms[1:]:combined="("+combined+" && "+t+")"
        body.append("  change "+combined+"=true")
        body.append("  rw ["+",".join(y for _,y in items)+"] <;> rfl")
        return nm,nm+"_checked"
    tree,th=combine(data["rootNode"],[])
    body.extend(["theorem covered (r : Row) (h : Candidate base r) :",
                 "    ∃ (id : Nat) (c : List Cell), bank[id]?=some c ∧ Matches c r :=",
                 "  Erdos132.StarQuota.covered h bank "+tree+" "+th,
                 "end "+space,"#print axioms "+space+".covered",""])
    (out/(module+".lean")).write_text("\n".join(body))
    return [*modules,module]

def main():
    models,output,selection=sys.argv[1:]
    output=Path(output).resolve();output.mkdir(exist_ok=True)
    generated=output/"data"; generated.mkdir(exist_ok=True)
    subprocess.run(["node",str(HERE/"replay_star_nine.mjs"),models,str(generated)],check=True)
    for name,h in DIGESTS.items():assert digest(generated/name)==h
    records={}
    for line in Path(models).read_text().splitlines():
        i,t,s,w=line.split()
        if t=="K" and s=="8":records[int(i)]=[w.count(str(c)) for c in range(5)]
    archive={"cubes":json.loads((generated/"obstruction-cubes.json").read_bytes()),
             "dags":json.loads((generated/"quota-dag.json").read_bytes())}
    for name in ["StarDecision", "StarQuota"]:shutil.copyfile(HERE/(name+".lean"),output/(name+".lean"))
    modules=["StarDecision","StarQuota"]
    for root in sorted(records):
        if selection=="interfaces":continue
        if selection=="others" and root in (5509,5514):continue
        if selection not in ("all","others") and str(root)!=selection:continue
        modules.extend(emit_root(archive,output,root,records[root]))
    lean=shutil.which("lean")
    version=subprocess.check_output([lean,"--version"],text=True).strip()
    assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
    env=dict(os.environ,LEAN_PATH=str(output)+os.pathsep+os.environ.get("LEAN_PATH",""))
    reports={}
    for module in modules:
        f=output/(module+".lean");raw=f.read_text()
        assert not re.search(r"\b(axiom|sorry|admit|unsafe|native_decide)\b",raw)
        cmd=[lean,"-j1","-o",module+".olean",f.name]
        print("+"," ".join(cmd),flush=True)
        run=subprocess.run(cmd,cwd=output,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,encoding="utf-8")
        print(run.stdout,flush=True)
        (output/(module+".log")).write_text(run.stdout,encoding="utf-8")
        run.check_returncode()
        for decl in re.findall(r"^#print axioms (\S+)",raw,re.M):
            assert "'"+decl+"' depends on axioms:" in run.stdout or "'"+decl+"' does not depend on any axioms" in run.stdout
        for msg in run.stdout.splitlines():
            if "depends on axioms:" in msg:
                assert set(v.strip() for v in msg.split("depends on axioms:")[1].strip().strip("[]").split(","))<={"propext","Quot.sound","Classical.choice"}
        reports[module]={"sha256":digest(f),"object_sha256":digest(output/(module+".olean")),"command":cmd,"exit":0,"stdout":run.stdout}
        (output/"report.json").write_text(json.dumps({"lean":version,"modules":reports},indent=2)+"\n",encoding="utf-8")
if __name__=="__main__": main()
