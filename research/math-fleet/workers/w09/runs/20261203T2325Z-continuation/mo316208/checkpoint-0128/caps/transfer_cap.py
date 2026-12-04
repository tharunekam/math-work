"""Positive upper-cap search with one nonzero parity-transfer group and a free sink."""
import argparse
import collections
import json
import subprocess
import tempfile
import time
from pathlib import Path
from search_cap import HERE,goal,candidates,verify,tile_library
from diagram_cap import blocked
from search import Formula,CADICAL
from validate import validate


def build(C,rad,k,oddfull,oddneutral,fix,noflow):
    req=goal(C,None);even=tile_library(rad,k)
    odd=json.loads(Path(oddfull).read_text())
    rows=candidates(C,even,odd,False,req)
    f=Formula();trans=[];mid=collections.defaultdict(list);su=collections.defaultdict(list);slots=collections.defaultdict(list);keys={}
    sink_flux= -4 if C%2==0 else 4
    for es,flux in rows:
        if flux and flux!=sink_flux:continue
        if flux and fix is not None and min(min(e) for e in es)!=fix:continue
        if not oddneutral and (es[0][0]-es[0][1])%2 and not flux:continue
        S=sum(es[0]);t=f.fresh();mid[S].append(t)
        if flux:trans.append(t)
        for a,b in es:
            if (a,b) not in keys:
                v=f.fresh();keys[a,b]=v;slots[a,0].append(v);slots[b,1].append(v)
            v=keys[a,b];su[v].append(t);f.clauses.append([-t,v]);
    f.exactly_one(trans)
    for S,vs in mid.items():
        # Free Boolean indicates the center has no chosen pattern.
        f.exactly_one(vs+[f.fresh()])
    for v,row in su.items():f.clauses.append([-v,*row])
    sinks={i:f.fresh() for i,k in req if k==0 and i%2==C%2}
    for i,v in sinks.items():slots[i,0].append(v)
    f.exactly_one(list(sinks.values()))
    for slot in req:f.exactly_one(slots[slot]);
    for (a,b),v in keys.items():
        if a<b and (b,a) in keys:f.clauses.append([-v,-keys[b,a]])
    return f,keys,sinks

def go(C,args):
    start=time.monotonic();f,keys,sinks=build(C,args.r,args.k,args.oddfull,args.oddneutral,args.fix,False);built=time.monotonic()-start
    status='UNKNOWN';covers=0
    with tempfile.TemporaryDirectory() as t:
        while True:
            cnf=Path(t)/'cap.cnf';f.save(cnf);rem=args.seconds+built-(time.monotonic()-start)
            if rem<=0:break
            cmd=[CADICAL,'-q',f'--seed={args.seed}'];
            if args.flags:cmd.extend(args.flags.split(','))
            try:z=subprocess.run([*cmd,str(cnf)],capture_output=True,timeout=rem)
            except subprocess.TimeoutExpired:break
            if z.returncode==20:status='UNSAT';break
            if z.returncode!=10:raise RuntimeError((z.returncode,z.stderr))
            assign={int(x) for l in z.stdout.splitlines() if l.startswith(b'v ') for x in l[2:].split() if int(x)>0};es={e for e,v in keys.items() if v in assign};sink=next(i for i,v in sinks.items() if v in assign);verify(C,es,sink);covers+=1
            cuts=blocked(C,es,sink)
            if not cuts:
                report=validate(C,es,sink=sink);status='SAT';(HERE/f'transfer-candidate-{C}.json').write_text(json.dumps({'C':C,'sink':sink,'edges':sorted(es),'verification':report},indent=2)+'\n');break
            for cut in cuts:f.clauses.append([-keys[e] for e in cut])
    row={'C':C,'free_sink':True,'one_transfer':True,'max_even_radius':args.r,'max_even_terms':args.k,'allow_neutral_odd':args.oddneutral,'transfer_min':args.fix,'vars':f.n,'clauses':len(f.clauses),'status':status,'covers':covers,'build':round(built,3),'seconds':round(time.monotonic()-start,3)}
    s=json.dumps(row);print(s,flush=True)
    with open(HERE/args.log,'a') as log:print(s,file=log)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('Cs',nargs='+',type=int);p.add_argument('--seconds',type=int,default=30);p.add_argument('--seed',type=int,default=1);p.add_argument('--log',default='transfer-free.jsonl');p.add_argument('--r',type=int,default=24);p.add_argument('--k',type=int,default=4);p.add_argument('--oddfull',default=str(HERE/'fullodd63.json'));p.add_argument('--oddneutral',action='store_true');p.add_argument('--fix',type=int);p.add_argument('--flags');args=p.parse_args()
    for C in args.Cs:go(C,args)
