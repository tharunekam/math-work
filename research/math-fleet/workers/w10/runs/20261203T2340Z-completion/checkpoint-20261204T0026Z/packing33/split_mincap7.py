"""Disjoint complete four-by-four two-hole signatures for q2552.
The corner classification is separately established by the RUP/hitting-clause
catalogue. These are branch results only, never whole-problem verdicts.
"""
from pathlib import Path
from itertools import product
import json,subprocess,hashlib,time,os,resource,sys
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'mincap7/split';OUT.mkdir(exist_ok=True)
PATTERNS=[[(2,3),(3,0)],[(0,3),(3,2)],[(0,0),(0,2)],[(0,0),(2,0)]]
def hv(r,c):return 3845+33*r+c
def build(i,j):
    lines=(ROOT/'mincap7/q2552.cnf').read_text().splitlines()
    selected=set(PATTERNS[i])|{(32-r,32-c) for r,c in PATTERNS[j]}
    units=[]
    for fr in [False,True]:
        for r,c in product(range(16),repeat=2):
            p=(32-r,32-c) if fr else (r,c)
            units.append([hv(*p) if p in selected else -hv(*p)])
    h=lines[0].split();h[-1]=str(int(h[-1])+len(units))
    dest=OUT/f'p{i}{j}.cnf'
    dest.write_text(' '.join(h)+'\n'+'\n'.join(lines[1:])+'\n'+''.join(' '.join(map(str,c))+' 0\n' for c in units))
    return dest,selected
def limits():
    os.sched_setaffinity(0,{1})
    resource.setrlimit(resource.RLIMIT_AS,(1600*1024**2,1600*1024**2))
def run(i,j,seconds):
    cnf,selected=build(i,j)
    cmd=['/workspace/scratch/993f2fea07fd/lean-env/lean-4.33.1-linux/bin/cadical','-q','--no-elim','--no-chrono',f'--seed={330700+4*i+j}','-t',str(seconds),str(cnf)]
    st=time.monotonic();p=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,preexec_fn=limits,timeout=seconds+15)
    cnf.with_suffix('.log').write_text(p.stdout)
    r={'patterns':[i,j],'status':{10:'SAT',20:'UNSAT',0:'UNKNOWN'}.get(p.returncode,'ERROR'),'elapsed':time.monotonic()-st,'exit':p.returncode,'command':cmd,'cnf_sha256':hashlib.sha256(cnf.read_bytes()).hexdigest(),'terminal_certificate':False,'scope':'one of16 completeq2552 signaturecases','whole_root_solved':False}
    if p.returncode==10:
        from prior_model import PYRAMIDS,cells
        ans={int(x) for l in p.stdout.splitlines() if l.startswith('v ') for x in l[2:].split() if int(x)>0}
        tiles=[t for k,t in enumerate(PYRAMIDS,1) if k in ans];used=set()
        for t in tiles:
            s=cells(t);assert not s&used;used|=s
        holes={(r,c) for r,c in product(range(33),repeat=2)}-used
        assert len(holes)<=14 and selected<=holes
        cnf.with_suffix('.witness.json').write_text(json.dumps({'tiles':tiles,'holes':sorted(holes)}))
    cnf.with_suffix('.result.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r),flush=True)
if __name__=='__main__':
    for i,j in product(range(4),repeat=2):run(i,j,int(sys.argv[1]) if len(sys.argv)>1 else 20)
