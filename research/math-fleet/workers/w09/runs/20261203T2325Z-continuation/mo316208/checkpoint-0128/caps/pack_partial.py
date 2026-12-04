"""Maximize the covered upper-cap vertices in a restricted neutral-tile library."""
import argparse,json,random,sys,time,warnings
import numpy as np
from scipy.optimize import Bounds,LinearConstraint,milp
from scipy.sparse import coo_matrix
from search_cap import HERE,candidates,goal,tile_library
from diagram_cap import blocked
from adaptive_cap import holes
from lift_partials import lift

def pack(C,sec,lib,odd,seed,to,outfile):
 t0=time.monotonic();rng=random.Random(seed);req=goal(C,None);index={q:i for i,q in enumerate(req)};rows=[es for es,f in candidates(C,lib,odd,False,req)];m=len(rows);slots=[[(a,0) for a,b in e]+[(b,1) for a,b in e] for e in rows];ri=[];ci=[];vs=[]
 for j,ss in enumerate(slots):
  for v in ss:ri.append(index[v]);ci.append(j);vs.append(1.)
 upper=[1.]*len(req);lower=[0.]*len(upper);cost=-np.array([len(e)+rng.random()/(len(req)+1) for e in rows]);best=None
 while m:
  rem=sec-(time.monotonic()-t0)
  if rem<=0:break
  A=coo_matrix((vs,(ri,ci)),shape=(len(upper),m)).tocsc()
  with warnings.catch_warnings():
   warnings.filterwarnings('ignore',message='Unrecognized options')
   res=milp(cost,integrality=np.ones(m),bounds=Bounds(0,1),constraints=LinearConstraint(A,np.array(lower),np.array(upper)),options={'time_limit':rem,'threads':1,'mip_rel_gap':0.005})
  if res.x is None:break
  inds=[j for j,v in enumerate(res.x) if v>.5];es={e for j in inds for e in rows[j]};cycles=blocked(C,es,0)
  if not cycles:best=es;break
  for c in cycles:
   ids={j for j in inds if set(rows[j])&set(c)};n=len(lower);upper.append(len(ids)-1.);lower.append(0.)
   for j in ids:ri.append(n);ci.append(j);vs.append(1.)
  # Always preserve a feasible incumbent after deleting any cycle-closing tiles.
  while cycles:
   c=cycles[0];j=min((j for j in inds if set(c)&set(rows[j])),key=lambda j:len(rows[j]));es-=set(rows[j]);cycles=blocked(C,es,0)
  if best is None or len(es)>len(best):best=es
 if best is None:return
 h=sum(t for i,t in holes(C,best));co,ext=lift(C,best,max(0,(to-C+7)//8))
 with open(HERE/outfile,'a') as f:print(json.dumps({'C':co,'edges':sorted(ext),'base_C':C,'missing_in':h}),file=f)
 print(json.dumps({'C':C,'lift_C':co,'missing_in':h,'rows':m,'seconds':round(time.monotonic()-t0,2)}),flush=True)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('Cs',nargs='+',type=int);p.add_argument('--seconds',type=float,default=15);p.add_argument('--seed',type=int,default=1);p.add_argument('--to',type=int,default=96);p.add_argument('--out',default='packing-seeds.jsonl');a=p.parse_args();lib=tile_library(36,5);odd=json.load(open(HERE/'fullodd63.json'))
 for C in a.Cs:pack(C,a.seconds,lib,odd,a.seed,a.to,a.out)
