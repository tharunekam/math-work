"""Iteratively improve neutral partial cap covers by exact neighborhood repair."""
import argparse
from collections import Counter,defaultdict
from functools import lru_cache
import json
import random
from pathlib import Path
import subprocess
import tempfile
import time
from search_cap import HERE,goal,verify,candidates,tile_library
from residue_sat import build
from validate import validate
from diagram_cap import blocked
from seam_repair import read
from search import CADICAL


def merge(groups):return {e for row in groups for e in row}
def holes(C,es):return set(goal(C,None))-{x for a,b in es for x in ((a,0),(b,1))}
def regroup(edges):
    d=defaultdict(list)
    for a,b in edges:d[a+b].append((a,b))
    return [tuple(sorted(v)) for v in d.values()]

@lru_cache(maxsize=10)
def support(C,wide=False):
    even=tile_library(35,5);odd=json.loads((HERE/'fullodd63.json').read_text())
    if wide:
        even=list(set(even)|set(tile_library(min((C+5)//2,65),4)))
        odd=odd+tile_library(min(C+5,121),5,True)
    real=[tuple(es) for es,fl in candidates(C,even,odd,False,goal(C,None))]
    covers=defaultdict(list);masks=[]
    for j,row in enumerate(real):
        t=[2*a for a,b in row]+[2*b+1 for a,b in row];masks.append(frozenset(t))
        for x in t:covers[x].append(j)
    return real,masks,covers

def guided(C,groups,absent,rng,wide=False):
    real,masks,covers=support(C,wide);vac={2*q+k for q,k in absent}
    occupied={bit:i for i,row in enumerate(groups) for a,b in row for bit in [2*a,2*b+1]}
    active=set(j for bit in vac for j in covers[bit]);cost=[]
    for j in rng.sample(sorted(active),min(950,len(active))):
        missing=masks[j]&vac
        conflicts={occupied[b] for b in masks[j]-missing}
        if not conflicts:score=-50
        else:score=0.8*len(conflicts)+0.2*sum(len(groups[k]) for k in conflicts)-1.2*len(missing)
        cost.append((score+rng.uniform(-3,3),j,conflicts))
    rng.shuffle(cost);cost.sort(key=lambda t:t[0]);
    for _,j,conflicts in cost[:8]:
        removed=set(conflicts);freeleft=[k for k in range(len(groups)) if k not in removed]
        extra=min(len(freeleft),rng.choice([0,1,2,3,5,7,10]));focus=list(vac|masks[j]);
        freeleft.sort(key=lambda k:min(abs(2*x-v) for e in groups[k] for x in e for v in focus)+rng.uniform(0,25))
        removed.update(freeleft[:extra]);candidate=merge([g for i,g in enumerate(groups) if i not in removed])|set(real[j]);
        if not blocked(C,candidate,0):return candidate
    return None

def solve(C,fixed,k,seconds,seed):
    t0=time.monotonic();req=holes(C,fixed)
    f,keys,_=build(C,required=req,forbidden={(b,a) for a,b in fixed},hole_budget=k)
    with tempfile.TemporaryDirectory() as t:
        cnf=Path(t)/'a.cnf'
        while time.monotonic()-t0<seconds:
            f.save(cnf);rem=max(.01,seconds-(time.monotonic()-t0))
            try:z=subprocess.run([CADICAL,'-q',f'--seed={seed}',str(cnf)],capture_output=True,timeout=rem)
            except subprocess.TimeoutExpired:return None
            if z.returncode==20:return None
            if z.returncode!=10:raise RuntimeError((z.returncode,z.stderr))
            ass={int(x) for l in z.stdout.splitlines() if l.startswith(b'v ') for x in l[2:].split() if int(x)>0};es=fixed|{e for e,v in keys.items() if v in ass};cy=blocked(C,es,0)
            if not cy:return es
            for cut in cy:f.clauses.append([-keys[e] for e in cut if e in keys])
    return None

def main():
 p=argparse.ArgumentParser();p.add_argument('files',nargs='+');p.add_argument('--time',type=float,default=150);p.add_argument('--per',type=float,default=1.8);p.add_argument('--seed',type=int,default=1);p.add_argument('--minc',type=int,default=68);p.add_argument('--guided',action='store_true');p.add_argument('--hold-transfer',action='store_true');p.add_argument('--wide-guided',action='store_true');p.add_argument('--explore',action='store_true');p.add_argument('--only-c',type=int);p.add_argument('--log',default='adaptive-cap.jsonl');a=p.parse_args();rng=random.Random(a.seed);pop=defaultdict(list);seen=set();record={};t0=time.monotonic();counters=Counter()
 def add(C,es,source):
    signature=(C,frozenset(es))
    if signature in seen:return
    if a.hold_transfer and sum((u%2==0)-(v%2==0) for u,v in es)!=(4 if C%2 else -4):return
    seen.add(signature);h=sum(k for i,k in holes(C,es));groups=regroup(es);tier=pop[h];tier.append((C,groups));
    if len(tier)>400:tier.pop(rng.randrange(len(tier)))
    if h<record.get(C,999):
      record[C]=h
      if h<=8:
       line={'C':C,'missing_in':h,'source':source,'seconds':round(time.monotonic()-t0,2),'seed':a.seed,'edges':sorted(es)}
       with open(HERE/('adaptive-partials-'+str(a.seed)+'.jsonl'),'a') as f:print(json.dumps(line),file=f)
 for fname in a.files:
  for l in Path(fname).read_text().splitlines():
   if not l:continue
   if l[0]=='{':
    d=json.loads(l);C=d['C'];es=set(map(tuple,d['edges']))
   else:
    C,sink,sp,rs=read(l);es=merge([row for s,z,row in rs]);
   if C<a.minc or (a.only_c and C!=a.only_c):continue
   groups=regroup(es)
   while (cs:=blocked(C,es,0)):
    cut=set(min(cs,key=len));group=min((g for g in groups if set(g)&cut),key=len);groups.remove(group);es.difference_update(group)
   add(C,es,'seed')
 if not pop:raise ValueError('no seeds')
 while time.monotonic()-t0<a.time:
  tiers=sorted(h for h,ls in pop.items() if ls);ix=min(len(tiers)-1,int(rng.expovariate(.85)));h=tiers[ix];C,gs=rng.choice(pop[h]);es=merge(gs);absent=holes(C,es)
  if not h:
   sink=next(i for i,k in absent if not k);verify(C,es,sink);report=validate(C,es,sink=sink);(HERE/f'adaptive-candidate-{C}.json').write_text(json.dumps({'C':C,'sink':sink,'edges':sorted(es),'verification':report},indent=2)+'\n');break
  count=min(len(gs),rng.choice([2,3,4,5,6,8,10,12]));mode=rng.randrange(4)
  if mode==0:released=set(rng.sample(range(len(gs)),count))
  else:
   central=rng.choice(sorted(absent))[0]; noise=rng.uniform(5,30)
   def feature(g):
    z=[q for e in g for q in e]
    if mode==1:return min(abs(x-central) for x in z)+noise*rng.random()
    if mode==2:return abs(sum(g[0])/2-central)+noise*rng.random()
    return min(abs(q-v) for q in z for v,k in absent)+noise*rng.random()
   released=set(sorted(range(len(gs)),key=lambda i:feature(gs[i]))[:count])
  fixed=merge([g for i,g in enumerate(gs) if i not in released]);
  if a.guided and rng.random()<.8:
   alt=guided(C,gs,absent,rng,a.wide_guided)
   if alt is not None:fixed=alt
  if a.hold_transfer:
   force={e for e in es if (e[0]-e[1])%2};new=fixed|force;outs={x for x,y in new};ins={y for x,y in new}
   if len(new)!=len(outs) or len(new)!=len(ins) or blocked(C,new,0):continue
   fixed=new
  k=h-rng.choice(([-3,-2,-1,-1,0,0,1,1,1,2,3] if a.explore else [0,1,1,1,2,3]));k=max(0,k)
  o=solve(C,fixed,k,a.per,rng.randrange(100000));counters['calls']+=1
  if o is not None:counters['feasible']+=1;add(C,o,'repair');j=sum(t for v,t in holes(C,o));counters['improved']+=int(j<h)
 row={'seed':a.seed,'seconds':round(time.monotonic()-t0,2),'best_missing_in':min(record.values()),'counts':counters,'guided':a.guided,'hold_transfer':a.hold_transfer,'wide_guided':a.wide_guided,'explore':a.explore,'states':len(seen),'best_by_C':record};s=json.dumps(row);print(s,flush=True)
 with open(HERE/a.log,'a') as f:print(s,file=f)
if __name__=='__main__':main()
