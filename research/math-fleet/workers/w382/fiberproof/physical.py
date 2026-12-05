"""Certify one even support by covering every 18-point odd selection with a forbidden pair."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha1,sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent
for sibling in ("extrema","segments","search"):
    sys.path.insert(0,str(HERE.parent/sibling))
from check import BASE,COMPILER,PIN,audit,kernel,imports
from annotate_cnf import build,dimacs
from generate import segment,sources
from geometry import finish,merged,original,wires
from partition_replay import bits,resolve
from rup_resolution import convert

def edge_rows(fixed):
    pairs={}
    for r in range(15):
        for i in range(45):
            for mode,a,b,x,y in (
                ("even",i,i+2*r+1,i+r,i+3*r+1),
                ("odd",i+r+1,i+3*r+2,i,i+2*r+1)):
                if max(a,b,x,y)<45 and (fixed>>a)&(fixed>>b)&1:
                    pairs.setdefault((1<<x)|(1<<y),(mode,i,r))
    return dict(sorted(pairs.items()))

def reachable_inputs(rows,derivation):
    n=len(rows)
    used=sorted({j for line in derivation for j in line if j<n})
    renumber={old:new for new,old in enumerate(used)}
    trimmed=[rows[j] for j in used]
    chains=[[renumber[j] if j<n else j-n+len(used) for j in line] for line in derivation]
    return trimmed,chains

def chain_proof(builddir,solver,checker,fixed):
    pairs=edge_rows(fixed)
    tags,originals=build(45,18,[])
    for m in pairs:
        originals.append((("excluded",m),[-(i+1) for i in range(45) if m>>i&1]))
    cnf=builddir/"original.cnf";cnf.write_bytes(dimacs(tags,originals))
    proof=builddir/"positive.lrat"
    solved=subprocess.run([solver,"--plain","--lrat","--no-binary","-q",cnf,proof],capture_output=True,text=True)
    assert solved.returncode==20 and "s UNSATISFIABLE" in solved.stdout
    v=subprocess.run([checker,cnf,proof],capture_output=True,text=True)
    assert v.returncode==0 and "VERIFIED" in v.stdout
    derivation,stats=convert(cnf,proof)
    rows,chains=reachable_inputs(originals,derivation)
    assert len(rows)==stats["used_input_rows"]
    vals=[bits(clause) for _,clause in rows]
    for line in chains:
        assert line and all(0<=j<len(vals) for j in line)
        clause=vals[line[0]]
        for j in line[1:]:clause=resolve(clause,vals[j])
        vals.append(clause)
    assert vals[-1]==(0,0)
    p="Anchor"+str(fixed)
    vectors=sources(builddir,p,vals,384);wire=wires(builddir,p,tags)
    ins=[original(builddir,p,45,18,i,rows[i:i+32],i//32) for i in range(0,len(rows),32)]
    outs=[]
    for i in range(0,len(chains),64):
        batch=chains[i:i+64];start=len(rows)+i
        mod,qual=segment(builddir,p,start,batch,i//64)
        outs.append(dict(module=mod,local=qual.removesuffix(".sound"),first=start,stop=start+len(batch)))
    support=[m for x in ins for m in x["words"]]
    a=merged(builddir,p,45,18,ins,0,True);b=merged(builddir,p,45,18,outs,0,False)
    coverage=finish(builddir,p,45,18,a,b,support)
    name=p+"Physical";ns="Erdos142Interval90."+p
    lines=["import "+coverage,"import FiberResolution",f"namespace {ns}.Physical",
           "open FourTermInterval Erdos142Interval90.CatalogueCNF Erdos142Interval90.FiberResolution",
           "set_option maxRecDepth 65536","set_option maxHeartbeats 0","def edges : List Edge := ["]
    witness=[]
    for m in support:
        mode,i,r=pairs[m];witness.append(f"  ⟨{m},.{mode} {i} {r}⟩")
    lines+=[",\n".join(witness)+"]",
            "private theorem same : GeometricCoverage.catalogue = edges.map Edge.support := by decide +kernel",
            f"theorem upper {{s : Nat → Bool}} (free : Free s 90) (inc : Contains (part s 0) 45 {fixed}) :",
            "    count (part s 1) 0 45 < 18 := by",
            f"  refine odd_bound (fixed:={fixed}) (rows:=edges) (by decide +kernel) ?_ free inc",
            "  intro o safe large","  rw [←same]","  exact GeometricCoverage.covered safe large",
            "#print axioms upper",f"end {ns}.Physical",""]
    (builddir/(name+".lean")).write_text("\n".join(lines))
    plan=[vectors[:-1],[vectors[-1],wire],[x["module"] for x in ins+outs],[a["module"],b["module"]],[coverage],[name]]
    info=dict(fixed=fixed,original_edges=len(pairs),used_edges=len(support),formula=sha256(cnf.read_bytes()).hexdigest(),
              raw_lrat_sha256=sha256(proof.read_bytes()).hexdigest(),resolution=stats,
              solver_command=[str(solver),"--plain","--lrat","--no-binary","-q",str(cnf),str(proof)],
              solver_stdout=solved.stdout,solver_exit=solved.returncode,independent_checker=[str(checker),str(cnf),str(proof)],
              checker_stdout=v.stdout,checker_exit=v.returncode)
    return plan,info,name,ns

def main(prior,builddir,solver,checker,fixed):
    builddir.mkdir(exist_ok=True,parents=True);done=set()
    version=subprocess.check_output(["lean","+"+PIN,"--version"],text=True).strip()
    assert COMPILER in version
    def common(n):
        if n in done or n=="Std":return
        dst=builddir/(n+".lean")
        if n in BASE:
            path,sha=BASE[n];data=(prior/path).read_bytes()
            assert sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==sha
            dst.write_bytes(data)
        elif n in {"FiberResolution","FiberApplication"}:shutil.copyfile(HERE/dst.name,dst)
        else:shutil.copyfile(HERE.parent/"lean"/dst.name,dst)
        for dep in imports(dst):common(dep)
        kernel(builddir,n);done.add(n)
    common("FiberResolution")
    plan,info,final,ns=chain_proof(builddir,solver,checker,fixed)
    for level in plan:
        with ThreadPoolExecutor(2) as pool:list(pool.map(lambda n:kernel(builddir,n),level))
    declarations=[(final,ns+".Physical.upper")]
    if fixed==31512205329045:
        common("FiberApplication")
        extra="AnchorFamily25"
        shutil.copyfile(HERE/(extra+".lean"),builddir/(extra+".lean"))
        kernel(builddir,extra)
        done.add(extra)
        declarations.extend((extra,"Erdos142Interval90.AnchorFamily25."+n) for n in ("covers25","reaches17"))
    info.update(compiler=version,worker=os.environ["GITHUB_SHA"],declarations=audit(builddir,"AuditPhysical",declarations),
                modules=sum(map(len,plan))+len(done),exit_status=0)
    (builddir/"result.json").write_text(json.dumps(info,indent=2)+"\n")

if __name__=="__main__":
    main(*(Path(s).resolve() for s in sys.argv[1:5]),int(sys.argv[5]))
