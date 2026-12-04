"""Join exact neutral midpoint groups to an upper frontier using optional long arcs."""
from bridge_cp import solve, full_slots, slots_of, HERE
from seam_repair import read
from diagram_cap import blocked
from pathlib import Path
import json, random, time, argparse

def run(a):
    rg=random.Random(a.seed)
    cases=[]
    for s in Path(a.seams).read_text().splitlines():
        C,sink,spare,rows=read(s)
        fixed=frozenset(e for _,_,edges in rows for e in edges)
        if not blocked(C,fixed,0):cases.append((C,rows,spare))
    rg.shuffle(cases)
    cases.sort(key=lambda x:x[2])
    done=set();start=time.monotonic();counts={}
    for i in range(6):
        for C,rows,spare in cases:
            if time.monotonic()-start>a.time:break
            if i==0:fixed=frozenset(e for _,_,edges in rows for e in edges)
            else:
                omit=set(rg.sample(range(len(rows)),min(i,len(rows))))
                fixed=frozenset(e for j,(_,_,edges) in enumerate(rows) if j not in omit for e in edges)
            if (C,fixed) in done:continue
            done.add((C,fixed));src,sink=rg.choice([(True,True),(False,True),(True,False),(False,False)])
            choice=10 if a.K==0 else a.K
            rec=solve(C,choice,a.per,a.seed,None,1,False,True,True,tuple(sorted(fixed)),src,sink)
            line=json.dumps(rec);counts[rec['status']]=counts.get(rec['status'],0)+1
            with open(a.log,'a') as log:print(line,file=log)
            if rec['status']=='SAT':print(line,flush=True);return
    print(json.dumps({'seams':len(cases),'tested':len(done),'seconds':round(time.monotonic()-start,2),'statuses':counts}),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('seams');p.add_argument('--K',type=int,default=14);p.add_argument('--per',type=float,default=3);p.add_argument('--time',type=int,default=120);p.add_argument('--seed',type=int,default=5);p.add_argument('--log',required=True);run(p.parse_args())
