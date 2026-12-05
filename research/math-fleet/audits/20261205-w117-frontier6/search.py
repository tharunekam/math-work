"""Search disjoint leaves of original W02 frontier 6; each positive result is checked against source."""
import gzip, hashlib, json, os, pathlib, sys, subprocess, tempfile
from pathlib import Path
sys.path.insert(0, os.environ["W117_RESIDUAL"])
from residual_rup import OriginalFormula, read_inputs, replay
from solve_shard import read_lrat

def dump(path, value, compressed=False):
    raw = (json.dumps(value, separators=(",",":"))+"\n").encode()
    path.write_bytes(gzip.compress(raw,mtime=0) if compressed else raw)

def search():
    root=Path(os.environ["W117_RESIDUAL"]); out=Path(os.environ["OUT"]); out.mkdir(exist_ok=True,parents=True)
    shard=int(os.environ["F6_SHARD"]); assert 0<=shard<8
    raw=(root/"frontier/signed-separation.json").read_bytes()
    assert hashlib.sha256(raw).hexdigest()=="71c1d494f7539da69a048e858f690864600738fdcdd4c227983259176f9f5ac0"
    old=json.loads(raw)["frontier"][6]; assert old["index"]==6
    initial=old["cube"]; assert -262 in initial and -249 in initial
    clauses,_,_=read_inputs(root/"inputs"); oracle=OriginalFormula(clauses)
    body=(root/"inputs/formula.cnf").read_bytes().split(b"\n",1)[1]
    leaves=[]
    def split(cube,address,remaining):
        conflict,_,mask=oracle.propagate(cube,[])
        if remaining==0 or conflict or not mask:
            leaves.append((address,cube));return {"leaf":address}
        candidates=[v for v in range(1,279) if mask&(1<<v)]
        v=candidates[len(candidates)//2];assert v not in cube and -v not in cube
        return {"variable":v,"when_true":split([v]+cube,address+"T",remaining-1),
                "when_false":split([-v]+cube,address+"F",remaining-1)}
    tree=split(initial,"r",5)
    dump(out/"tree.json",{"source_sha256":hashlib.sha256(raw).hexdigest(),"frontier":6,"cube":initial,"tree":tree,"guards":dict(leaves)})
    verified=[]; unconcluded=[]
    with tempfile.TemporaryDirectory() as tmp:
        for i,(name,cube) in enumerate(leaves):
            if i%8!=shard:continue
            steps,_=oracle.proof(cube,6,127)
            method="original-clause-DPLL6"
            if steps is None:
                inp=Path(tmp)/"guard.cnf"; lrat=Path(tmp)/"proof.lrat";lrat.unlink(missing_ok=True)
                inp.write_bytes(f"p cnf 278 {len(clauses)+len(cube)}\n".encode()+body+
                    "".join(f"{v} 0\n" for v in cube).encode())
                proc=subprocess.run([os.environ["CADICAL"],"--plain","--lrat","--no-binary","-q","-c","12000",str(inp),str(lrat)],capture_output=True)
                if proc.returncode==20: steps=read_lrat(clauses,cube,lrat);method="cadical-plain-12000"
                elif proc.returncode!=0: raise RuntimeError(f"unexpected solver exit {proc.returncode}: {proc.stdout[-300:]}")
            if steps is None:
                unconcluded.append(name);continue
            replay(clauses,cube,steps)
            path=out/f"case-{name}.json.gz"
            dump(path,{"frontier":6,"path":name,"cube":cube,"formula_sha256":"0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729","original_clauses":len(clauses),"steps":steps},True)
            verified.append({"leaf":name,"steps":len(steps),"hints":sum(len(h) for _,h in steps),"size":path.stat().st_size,
                            "sha256":hashlib.sha256(path.read_bytes()).hexdigest(),"method":method})
            print("VERIFIED",verified[-1],flush=True)
            subprocess.run(["bash",os.environ["SAVE_F6"],str(path)],check=True)
    report={"source_worker_base":"ef80bddefddf4d76010cdf767cb4882a2995c21b","frontier":6,"shard":shard,"depth":5,"total_leaves":len(leaves),"checked":verified,
            "unresolved":unconcluded,"run":os.environ["GITHUB_RUN_ID"],"whole_H4":False}
    dst=out/f"shard-{shard}.json";dump(dst,report)
    if shard==0:subprocess.run(["bash",os.environ["SAVE_F6"],str(out/"tree.json")],check=True)
    subprocess.run(["bash",os.environ["SAVE_F6"],str(dst)],check=True)

if __name__=="__main__":search()
