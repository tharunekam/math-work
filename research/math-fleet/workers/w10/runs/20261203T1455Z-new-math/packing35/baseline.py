from pathlib import Path
import sys, json, subprocess, hashlib, time
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'source-audit/release-0937'))
from prior_model import exact_cover, rectangle, cells

out=ROOT/'baseline';out.mkdir(exist_ok=True)
board=rectangle(0,35,0,35)
tiles,hv,n,clauses=exact_cover([board],[15])
p=out/'full35-cap15.cnf'
with p.open('w') as f:
    f.write(f'p cnf {n} {len(clauses)}\n')
    for c in clauses:f.write(' '.join(map(str,c))+' 0\n')
meta={'n':35,'hole_cap':15,'variables':n,'clauses':len(clauses),'placements':len(tiles),'cnf_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'scope':'all unrestricted packings; no asserted corner lemmas'}
(out/'input.json').write_text(json.dumps(meta,indent=2)+'\n')
print(meta,flush=True)
solver='/workspace/scratch/993f2fea07fd/lean-env/lean-4.33.1-linux/bin/cadical'
cmd=[solver,'-t','180','--seed=0',str(p),str(out/'full35-cap15.drat')]
start=time.monotonic()
with (out/'solver.log').open('w') as f: ret=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT)
result={'exit_code':ret.returncode,'elapsed':time.monotonic()-start,'status':{0:'UNKNOWN',10:'SAT',20:'UNSAT'}.get(ret.returncode,'ERROR'),'command':cmd}
if ret.returncode==10:
    true={int(w) for l in (out/'solver.log').read_text().splitlines() if l.startswith('v ') for w in l[2:].split() if int(w)>0}
    chosen=[t for i,t in enumerate(tiles,1) if i in true];used=set()
    for t in chosen:
        q=cells(t);assert used.isdisjoint(q);used|=q
    assert len(board-used)<=15
    assert all(((v in true)==(p not in used)) for p,v in hv.items())
    result.update(placements=chosen,holes=sorted(board-used),tile_count=len(chosen))
(out/'result.json').write_text(json.dumps(result,indent=2)+'\n')
print(result if ret.returncode!=10 else {k:v for k,v in result.items() if k!='placements'},flush=True)
