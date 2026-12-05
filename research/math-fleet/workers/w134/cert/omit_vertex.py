"""Check which restricted ground sets can still force the exact finite outcome."""
from pathlib import Path
import sys,tempfile,subprocess
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from geometric_cnf import instance
import concurrent.futures
vs,rows=instance()
solver=Path(sys.argv[1]);root=Path(sys.argv[2])
def solve(skip):
    banned={i for i,v in enumerate(vs,1) if skip in (v[1:] if v[0]=='color' else v[2:])}
    rr=[cl for _,cl in rows if all(abs(x) not in banned for x in cl)]
    with tempfile.NamedTemporaryFile(dir=root,mode='w') as f:
        print("p cnf",len(vs),len(rr),file=f)
        for c in rr:print(*c,0,file=f)
        f.flush()
        p=subprocess.run([str(solver),'--plain','--stabilizeonly','--no-chrono',f.name],stdout=subprocess.PIPE,text=True)
        assert p.returncode in (10,20)
        return (skip,p.returncode,len(rr))
with concurrent.futures.ThreadPoolExecutor(3) as pool:
 for r in pool.map(solve,range(16)): print(*r,flush=True)
