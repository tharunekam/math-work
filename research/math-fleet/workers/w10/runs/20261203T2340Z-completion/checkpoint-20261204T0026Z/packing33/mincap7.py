"""Exhaustive minimum-cap-seven cases of a 14-hole 33-square.

This is a partition component, not an unrestricted refutation. All V placements
are retained; only the proven branch's quadrant budgets and central cross are
fixed. No symmetry is imposed on the placements themselves.
"""
from pathlib import Path
from itertools import product
import sys, json, subprocess, time, os, resource, hashlib

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from prior_model import exact_cover,rectangle,cells
from explore import trial,boardmask

CAD='/workspace/scratch/993f2fea07fd/lean-env/lean-4.33.1-linux/bin/cadical'
OUT=ROOT/'mincap7'
OUT.mkdir(exist_ok=True)

def build(a):
    quadrants=[rectangle(0,16,0,16),rectangle(0,16,17,33),rectangle(17,33,0,16),rectangle(17,33,17,33)]
    cross={(16,c) for c in range(33)}|{(r,16) for r in range(33)}
    tiles,holes,v,cnf=exact_cover(quadrants+[cross],[a,7-a,7-a,a,0])
    assert len(tiles)==3844 and len(holes)==1089
    masks=json.loads((ROOT/'local-hole-cuts.json').read_text())
    lift=json.loads((ROOT.parent/'packing-computation/lift17/nw-masks.json').read_text())
    replay=[]
    for mask in lift:
        result,nodes=trial(boardmask(map(tuple,mask)),60000)
        assert result is False
        replay.append(nodes)
    for mask in masks+lift:
        for fr,fc in product([False,True],repeat=2):
            cnf.append([holes[32-r if fr else r,32-c if fc else c] for r,c in mask])
    path=OUT/f'q{a}{7-a}{7-a}{a}.cnf'
    path.write_text(f'p cnf {v} {len(cnf)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in cnf))
    receipt={'side':33,'minimum_cap':7,'quadrant_upper_budgets':[a,7-a,7-a,a],'central_cross_hole_free':True,'all_physical_tiles':len(tiles),'variables':v,'clauses':len(cnf),'derived_geometry_cuts':4*(len(masks)+len(lift)),'n33_lift_direct_search_nodes':replay,'cnf_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'scope':'one of two exhaustive symmetry-normalized minimum-cap-seven cases; not entire conjecture'}
    path.with_suffix('.model.json').write_text(json.dumps(receipt,indent=2)+'\n')
    return path,tiles,holes,quadrants,cross

def run(a,seconds=180):
    path,tiles,holes,quadrants,cross=build(a)
    def limits():
        os.sched_setaffinity(0,{1})
        resource.setrlimit(resource.RLIMIT_AS,(1600*1024**2,1600*1024**2))
    start=time.monotonic()
    command=[CAD,'-q','--seed=330700+a','-t',str(seconds),str(path)]
    command[2]=f'--seed={330700+a}'
    p=subprocess.run(command,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,preexec_fn=limits,timeout=seconds+30)
    log=path.with_suffix('.log');log.write_text(p.stdout)
    status={10:'SAT',20:'UNSAT',0:'UNKNOWN'}.get(p.returncode,'ERROR')
    receipt={'case':a,'status':status,'exit_code':p.returncode,'elapsed':time.monotonic()-start,'command':command,'terminal_certificate':False,'whole_root_solved':False,'log_sha256':hashlib.sha256(log.read_bytes()).hexdigest()}
    if p.returncode==10:
        ans={int(x) for line in p.stdout.splitlines() if line.startswith('v ') for x in line[2:].split() if int(x)>0}
        selected=[t for i,t in enumerate(tiles,1) if i in ans]
        used=set()
        for t in selected:
            z=cells(t);assert len(z)==5 and not z&used;used|=z
        hs=set(holes)-used
        assert len(hs)<=14 and not hs&cross
        assert all(len(q&hs)<=k for q,k in zip(quadrants,[a,7-a,7-a,a]))
        path.with_suffix('.witness.json').write_text(json.dumps({'tiles':selected,'holes':sorted(hs)},separators=(',',':')))
        receipt['tiles']=len(selected);receipt['holes']=len(hs)
    path.with_suffix('.result.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt),flush=True)

if __name__=='__main__':
    for a in [2,3]:run(a,int(sys.argv[1]) if len(sys.argv)>1 else 180)
