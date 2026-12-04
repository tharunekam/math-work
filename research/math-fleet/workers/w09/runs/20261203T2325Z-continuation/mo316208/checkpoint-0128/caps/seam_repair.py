"""Rebuild the open slots of two partial caps with unrestricted exact midpoint sums."""
import argparse
from collections import Counter
from fractions import Fraction
import json
import random
import subprocess
import tempfile
import time
from pathlib import Path
from search_cap import HERE,goal,verify
from residue_sat import build
from diagram_cap import blocked
from validate import validate
from search import CADICAL

def read(line):
    head,*parts=line.strip().split('|');C,sink,spare=map(int,head.split());rows=[]
    for part in parts:
        side,rank,*pairs=map(int,part.split());es=list(zip(pairs[::2],pairs[1::2]));rows.append((side,rank,es))
        assert len({a+b for a,b in es})==1 and not sum(Fraction(1,a-b) for a,b in es)
    req=set(goal(C,None));fixed={e for _,_,es in rows for e in es};slots=[a for e in fixed for a in [(e[0],0),(e[1],1)]]
    assert len(slots)==len(set(slots)) and set(slots)<=req
    assert len(req)-len(slots)-(sink>=0)==spare
    return C,sink,spare,rows

def solve(C,sink,rows,release,seconds,seed,free):
    fixed={e for side,rank,es in rows if rank>=release for e in es}
    if blocked(C,fixed,sink):return 'FIXED_CYCLE',0,None
    req=set(goal(C,None))-{t for a,b in fixed for t in ((a,0),(b,1))}
    if sink>=0 and not free:req.remove((sink,0))
    else:free=True
    f,keys,sinks=build(C,free,required=req,forbidden={(b,a) for a,b in fixed});covers=0;t0=time.monotonic()
    with tempfile.TemporaryDirectory() as tmp:
        cnf=Path(tmp)/'seam.cnf'
        while True:
            f.save(cnf);remaining=seconds-(time.monotonic()-t0)
            if remaining<=0:return 'UNKNOWN',covers,None
            try:z=subprocess.run([CADICAL,'-q',f'--seed={seed}',str(cnf)],capture_output=True,timeout=remaining)
            except subprocess.TimeoutExpired:return 'UNKNOWN',covers,None
            if z.returncode==20:return 'UNSAT',covers,None
            if z.returncode!=10:raise RuntimeError((z.returncode,z.stderr))
            vals={int(x) for l in z.stdout.splitlines() if l.startswith(b'v ') for x in l[2:].split() if int(x)>0}
            if free:sink=next(i for i,v in sinks.items() if v in vals)
            es=fixed|{e for e,v in keys.items() if v in vals};verify(C,es,sink);covers+=1;cuts=blocked(C,es,sink)
            if not cuts:
                report=validate(C,es,sink=sink);data={'C':C,'sink':sink,'edges':sorted(es),'verification':report};(HERE/f'seam-candidate-{C}.json').write_text(json.dumps(data,indent=2)+'\n');return 'SAT',covers,data
            for cycle in cuts:f.clauses.append([-keys[e] for e in cycle if e in keys])

def main():
    p=argparse.ArgumentParser();p.add_argument('inputs',nargs='+');p.add_argument('--time',type=float,default=90);p.add_argument('--per',type=float,default=3);p.add_argument('--release',type=int,nargs='+',default=[1,2,3,4]);p.add_argument('--seed',type=int,default=2);p.add_argument('--free',action='store_true');p.add_argument('--log',default='seam-repair.jsonl');a=p.parse_args()
    raw=set(l for f in a.inputs for l in Path(f).read_text().splitlines() if l);rows=[read(l) for l in raw];rows=[r for r in rows if r[0]>60];rng=random.Random(a.seed);rng.shuffle(rows);rows.sort(key=lambda q:q[2]//4);seen=set();out=Counter();nc=0;t0=time.monotonic();best=None
    for C,sink,spare,rs in rows:
        for dep in a.release:
            if time.monotonic()-t0>a.time or best:break
            fix=frozenset(e for s,k,es in rs if k>=dep for e in es);key=(C,sink if not a.free else None,fix)
            if key in seen or not fix:continue
            seen.add(key);status,ct,data=solve(C,sink,rs,dep,a.per,a.seed,a.free);out[(dep,status)]+=1;nc+=ct;best=data
            if best:break
        if time.monotonic()-t0>a.time or best:break
    info={'seams':len(rows),'input_holes':sorted({r[2] for r in rows}),'seconds':round(time.monotonic()-t0,3),'free_sink':a.free,'seed':a.seed,'covers':nc,'statuses':{str(k):v for k,v in sorted(out.items())},'candidate':bool(best)}
    line=json.dumps(info);print(line,flush=True)
    with open(HERE/a.log,'a') as log:print(line,file=log)
if __name__=='__main__':main()
