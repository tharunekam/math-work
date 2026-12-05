"""Build finite Erdős 107 H1 certificates and validate them independently."""
import argparse
import concurrent.futures
import gzip
import hashlib
import itertools
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile

W93 = Path("research/math-fleet/workers/w93").resolve()
sys.path.insert(0, str(W93))
sys.path.insert(0, str(W93 / "cert"))
import geometric_cnf
from replay import replay

PINS = ((6,7,8,True), (7,8,9,False), (6,7,9,False), (6,8,9,False),
        (4,5,6,False), (7,10,11,False), (5,7,9,False))
geometric_cnf.FIXED = PINS
VARS, ROWS = geometric_cnf.instance()
TARGET = "Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H3.R2.H1"
OUT = Path("verification/w138-e107-solver/results").resolve()
def sha(b):
    return hashlib.sha256(b).hexdigest()
def encode(x, table):
    return (1 if x > 0 else -1) * table[abs(x)-1]
def dimacs(path, table):
    with path.open("w") as file:
        print("p cnf", len(VARS), len(ROWS), file=file)
        for _, clause in ROWS:
            print(*(encode(lit,table) for lit in clause),0,file=file)
def model(assignment):
    def sign(triple):
        return assignment[VARS.index(("color",*triple))+1]
    pts=range(16)
    def subsets(n): return list(itertools.combinations(pts,n))
    triples = list(itertools.combinations(pts,3))
    colors = {t:sign(t) for t in triples}
    assert all(colors[a,b,c]==bit for a,b,c,bit in PINS)
    for quad in subsets(4):
        seq=[colors[t] for t in itertools.combinations(quad,3)]
        assert sum(a!=b for a,b in zip(seq,seq[1:]))<=1
    def monochrome(subset,bit):
        return all(colors[t] == bit for t in itertools.combinations(subset,3))
    assert not any(monochrome(s,True) for s in subsets(5))
    assert not any(monochrome(s,False) for s in subsets(6))
    for n,m in ((4,4),(5,3)):
        def ends(size,bit):
            return {(s[0],s[-1]) for s in subsets(size)
                    if all(colors[t]==bit for t in zip(s,s[1:],s[2:]))}
        assert ends(n,False).isdisjoint(ends(m,True))
    caps=[list(s) for s in subsets(5) if monochrome(s,False)]
    return {"true_triples":[t for t in triples if colors[t]],"false_five":caps[:1],
            "exact_counterexample":bool(caps)}
def solve(seed, cadical, original):
    with tempfile.TemporaryDirectory() as temp:
        d=Path(temp); inp=d/"input.cnf"; raw=d/"raw.lrat"; translated=d/"mapped.lrat"; trimmed=d/"checked.lrat"
        perm=list(range(1,len(VARS)+1));random.Random(seed).shuffle(perm)
        inverse=[0]*len(VARS)
        for j,x in enumerate(perm,1):inverse[x-1]=j
        dimacs(inp,perm)
        command=[cadical,"--plain","--stabilizeonly","--no-chrono","--lrat","--no-binary",str(inp),str(raw)]
        proc=subprocess.run(command,stdout=subprocess.PIPE,encoding="utf-8",timeout=180)
        if proc.returncode==10:
            vals={abs(encode(int(l),inverse)):int(l)>0 for line in proc.stdout.splitlines()
                  if line.startswith("v ") for l in line[2:].split() if l!="0"}
            data=model(vals)
            (OUT/f"model-{seed}.json").write_text(json.dumps(data)+"\n")
            return {"seed":seed,"verdict":"SAT","exact_counterexample":data["exact_counterexample"]}
        if proc.returncode!=20:raise RuntimeError(f"Unexpected solver exit {proc.returncode}")
        with raw.open() as src, translated.open("w") as dst:
            for line in src:
                words=line.split()
                if words[1]=="d":continue
                vals=list(map(int,words));split=vals.index(0,1)
                hints=vals[split+1:-1]
                if min(hints,default=1)<=0:raise ValueError("Non-RUP hint")
                print(vals[0],*(encode(x,inverse) for x in vals[1:split]),0,*hints,0,file=dst)
        replay(original,translated,trimmed)
        text=trimmed.read_bytes()
        bases=set();hcount=0;steps=0
        for line in text.decode().splitlines():
            vals=list(map(int,line.split()));i=vals.index(0,1); hints=vals[i+1:-1]
            hcount+=len(hints);steps+=1;bases.update(v for v in hints if v<=len(ROWS))
        name=f"seed-{seed}.lrat.gz";(OUT/name).write_bytes(gzip.compress(text,compresslevel=6,mtime=0))
        return {"seed":seed,"verdict":"UNSAT_INDEPENDENT_RUP_REPLAY","input_rows_used":len(bases),
                "rup_steps":steps,"hint_references":hcount,"lrat_sha256":sha(text),"file":name}
def main():
    parser=argparse.ArgumentParser();parser.add_argument("--cadical",required=True);parser.add_argument("--seeds",default="19,0,1,2,3,7,12,42");args=parser.parse_args()
    OUT.mkdir(parents=True,exist_ok=True)
    orig=OUT/"instance.cnf";dimacs(orig,list(range(1,len(VARS)+1)))
    source_hash=sha(orig.read_bytes());seeds=list(map(int,args.seeds.split(",")))
    result=dict(problem=TARGET,pins=PINS,cnf_sha256=source_hash,variables=len(VARS),clauses=len(ROWS),
                source="76b66dfd258c8629c4673b3772450c8239c3bfbd",cadical=subprocess.check_output([args.cadical,"--version"],text=True).strip(),trials=[])
    note=OUT/"SAT_RECEIPT.json"
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as executor:
        futures={executor.submit(solve,seed,args.cadical,orig):seed for seed in seeds}
        for fut in concurrent.futures.as_completed(futures):
            try: rec=fut.result()
            except Exception as exc:rec={"seed":futures[fut],"verdict":"ERROR","error":str(exc)}
            result["trials"].append(rec);note.write_text(json.dumps(result,indent=2)+"\n");print(rec,flush=True)
    usable=[r for r in result['trials'] if r["verdict"].startswith("UNSAT")]
    if usable:
        best=min(usable,key=lambda r: (r["hint_references"],r["rup_steps"]))
        result["best_initial_lrat"]=best
        (OUT/"best.lrat.gz").write_bytes((OUT/best["file"]).read_bytes())
    result["trials"].sort(key=lambda r:r["seed"]);note.write_text(json.dumps(result,indent=2)+"\n")
    orig.unlink()
    if not usable and not any(r["verdict"]=="SAT" for r in result['trials']):raise RuntimeError("All solver trials failed")
if __name__=="__main__":main()
