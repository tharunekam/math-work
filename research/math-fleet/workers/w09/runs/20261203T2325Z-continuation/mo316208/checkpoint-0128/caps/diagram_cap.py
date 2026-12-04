"""Exact upper-cap midpoint constraints as reduced ternary decision diagrams."""
import argparse
import collections
import functools
import json
import math
from pathlib import Path
import subprocess
import tempfile
import time
from search_cap import HERE, goal, verify
from search import CADICAL, Formula, moduli, simplify
from validate import validate

@functools.cache
def prime_order(d):
    powers=[]
    r=d
    for p in range(2,d+1):
        if r%p: continue
        q=1
        while r%p==0:
            q*=p
            r//=p
        powers.append(q)
        if r==1:break
    return tuple(sorted(powers,reverse=True))

def install(f,opts,var,flow):
    ds=sorted(opts,key=lambda d:(prime_order(d),d),reverse=True)
    W=math.lcm(*ds);co={d:W//d for d in ds};mods=moduli(co,W)
    simplify(opts,mods,co)
    for (d,s),v in var.items():
        if s not in opts[d]: f.clauses.append([-v])
    ds=[d for d in ds if len(opts[d])>1]
    if not ds:return
    bounds=[(0,0)]*(len(ds)+1);gcds=[0]*(len(ds)+1)
    for i in reversed(range(len(ds))):
        d=ds[i];w=co[d];lo,hi=bounds[i+1]
        bounds[i]=(lo+w*min(opts[d]),hi+w*max(opts[d]));gcds[i]=math.gcd(w,gcds[i+1])
    nodes={};cache={};su=collections.defaultdict(list);parents=collections.defaultdict(list)
    def rec(i,z):
        if i==len(ds):return 1 if z==0 else 0
        lo,hi=bounds[i]
        if not lo<=-z<=hi or z%gcds[i]:return 0
        k=(i,z)
        if k in cache:return cache[k]
        d=ds[i];successors=tuple(rec(i+1,z+s*co[d]) if s in opts[d] else 0 for s in [-1,0,1]);j=(i,successors)
        if not any(successors): v=0
        elif j in nodes:v=nodes[j]
        else:
            v=f.fresh();nodes[j]=v
            active=[]
            for s,n in zip([-1,0,1],successors):
                if not n:continue
                lit=[var[d,s]] if s else [-var[d,k] for k in opts[d] if k]
                if n!=1:lit.append(n)
                if flow:lit.append(v)
                w=f.fresh();active.append(w)
                f.clauses.extend([[-w,k] for k in lit]);
                if flow:
                    su[d,s].append(w)
                    if n!=1: parents[n].append(w)
            f.clauses.append([-v,*active])
        cache[k]=v;return v
    rt=rec(0,0);f.clauses.append([rt]);
    if flow:
        for n,ar in parents.items(): f.clauses.append([-n,*ar])
        for d in ds:
            for s in opts[d]:
                cond=[-var[d,s]] if s else [var[d,k] for k in opts[d] if k]
                f.clauses.append([*cond,*su[d,s]])

def build(C,flow=True,sink_par=None):
    req=set(goal(C,None));roof=max(x for x,k in req);f=Formula();f.clauses.append([f.fresh()]);keys={};slots=collections.defaultdict(list)
    for S in range(1,2*roof):
        opts={};var={}
        for d in range(1+(S%2==0),min(S,2*roof-S)+1,2):
            sings={0}
            for s in [-1,1]:
                a,b=(S-s*d)//2,(S+s*d)//2
                if (a,0) not in req or (b,1) not in req:continue
                sings.add(s);v=f.fresh();var[d,s]=keys[a,b]=v;slots[a,0].append(v);slots[b,1].append(v)
            if len(sings)>1:opts[d]=sings
            if len(sings)==3:f.clauses.append([-var[d,-1],-var[d,1]])
        if opts:install(f,opts,var,flow)
    sinks={i:f.fresh() for i,k in sorted(req) if k==0 and i%2==C%2}
    for i,v in sinks.items():slots[i,0].append(v)
    f.exactly_one(list(sinks.values()))
    for s in sorted(req):f.exactly_one(slots[s])
    return f,keys,sinks

def blocked(C,degree,sink):
    nxt=dict(degree);from boundary import PACKET
    for j in range(30):
        nxt.update((C+8*j-a,C+8*j-b) for a,b in PACKET)
    visited=set();cuts=[]
    for source in list(nxt):
        local={};v=source
        while v in nxt and v not in visited and v not in local:
            local[v]=len(local);v=nxt[v]
        if v in local:
            c=[(x,nxt[x]) for x,i in local.items() if i>=local[v] and (x,nxt[x]) in degree]
            assert c;cuts.append(c)
        visited.update(local)
    return cuts

def go(C,args):
    start=time.monotonic();f,keys,sinks=build(C,not args.no_flow);built=time.monotonic()-start
    status='UNKNOWN';covers=0
    with tempfile.TemporaryDirectory() as t:
        while True:
            cnf=Path(t)/'cap.cnf';f.save(cnf);rem=args.seconds+ built-(time.monotonic()-start)
            if rem<=0:break
            try: z=subprocess.run([CADICAL,'-q',f'--seed={args.seed}',str(cnf)],capture_output=True,timeout=rem)
            except subprocess.TimeoutExpired:break
            if z.returncode==20:status='UNSAT';break
            if z.returncode!=10:raise RuntimeError((z.returncode,z.stderr))
            assign={int(x) for l in z.stdout.splitlines() if l.startswith(b'v ') for x in l[2:].split() if int(x)>0};es={e for e,v in keys.items() if v in assign};sink=next(i for i,v in sinks.items() if v in assign);verify(C,es,sink);covers+=1
            cuts=blocked(C,es,sink)
            if not cuts:
                report=validate(C,es,sink=sink);status='SAT';(HERE/f'diagram-candidate-{C}.json').write_text(json.dumps({'C':C,'sink':sink,'edges':sorted(es),'verification':report},indent=2)+'\n');break
            for cut in cuts:f.clauses.append([-keys[e] for e in cut])
    row={'C':C,'free_sink':True,'flow':not args.no_flow,'vars':f.n,'clauses':len(f.clauses),'status':status,'covers':covers,'build':round(built,3),'seconds':round(time.monotonic()-start,3)}
    s=json.dumps(row);print(s,flush=True)
    with open(HERE/args.log,'a') as log:print(s,file=log)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('Cs',nargs='+',type=int);p.add_argument('--seconds',type=int,default=40);p.add_argument('--seed',type=int,default=1);p.add_argument('--log',default='diagram-free.jsonl');p.add_argument('--no-flow',action='store_true');args=p.parse_args()
    for C in args.Cs:go(C,args)
