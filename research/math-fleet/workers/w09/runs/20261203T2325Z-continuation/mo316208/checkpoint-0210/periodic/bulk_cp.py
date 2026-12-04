"""Seek a different zero-cost periodic bulk with fewer infinite strands."""
from pathlib import Path
from fractions import Fraction
from collections import defaultdict
import sys,json,time,argparse,importlib.util
sys.path.insert(0,'/tmp/oma-w09-cpsat')
from ortools.sat.python import cp_model
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('periodic_search',HERE/'search.py')
mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)

def run(p,budget,odd=False,goal=7):
 start=time.monotonic();ids,tiles=mod.build(p,70,4,False,30)
 model=cp_model.CpModel();vs=[model.new_bool_var(f't{i}')for i in range(len(tiles))]
 slots=defaultdict(list)
 for i,t in enumerate(tiles):
  for s in t['slots']:slots[s].append(vs[i])
 for s in range(2*p):model.add_exactly_one(slots[s])
 model.add(sum(v*t['shift']for v,t in zip(vs,tiles))==p)
 if odd:
  # Translate an odd-midpoint tile to midpoint 1/2 modulo the period.
  model.add(sum(v for v,t in zip(vs,tiles)if t['edges'][0][0]+t['edges'][0][1]==1)>=1)
 model.minimize(sum(v*sum(abs(b-a)for a,b in t['edges'])for v,t in zip(vs,tiles)))
 rounds=0;best=None
 while time.monotonic()-start<budget:
  solver=cp_model.CpSolver();solver.parameters.max_time_in_seconds=budget-(time.monotonic()-start)
  solver.parameters.num_search_workers=1;solver.parameters.stop_after_first_solution=True;solver.parameters.random_seed=821+rounds
  status=solver.status_name(solver.solve(model))
  if status not in ('FEASIBLE','OPTIMAL'):
   print(json.dumps({'period':p,'status':status,'rounds':rounds,'seconds':round(time.monotonic()-start,3)}),flush=True);break
  take=[i for i,v in enumerate(vs)if solver.value(v)];es=[e for i in take for e in tiles[i]['edges']]
  nxt={a%p:b%p for a,b in es};jump={a%p:b-a for a,b in es};owner={a%p:i for i in take for a,b in tiles[i]['edges']}
  assert len(nxt)==p and len(set(nxt.values()))==p and sum(jump.values())==p
  for s in {a+b for a,b in es}:assert sum((Fraction(1,a-b)for a,b in es if a+b==s),Fraction())==0
  unseen=set(nxt);cycles=[];winds=[]
  while unseen:
   x=min(unseen);cy=[]
   while x not in cy:cy.append(x);x=nxt[x]
   assert x==cy[0];unseen-=set(cy);cycles.append(cy)
   assert sum(jump[x]for x in cy)%p==0;winds.append(sum(jump[x]for x in cy)//p)
  rounds+=1
  zero=[cy for cy,w in zip(cycles,winds)if w==0]
  if zero:
   for cy in zero:model.add_bool_or([vs[i].Not()for i in set(owner[x]for x in cy)])
  else:
   strands=sum(map(abs,winds));record={'period':p,'status':'candidate_bulk_only','rounds':rounds,'tiles':[tiles[i]['edges']for i in take],'edges':es,'jumps':[jump[i]for i in range(p)],'cycles':cycles,'windings':winds,'strands':strands,'exact_rational_checked':True,'upper_cap':None,'full_root_solution':False}
   if best is None or strands<best:
    best=strands;print(json.dumps(record),flush=True);(HERE/f'bulk-candidate-{p}-{strands}.json').write_text(json.dumps(record,indent=2)+'\n')
    if strands<=goal:break
   model.add_bool_or([vs[i].Not()for i in take])
  if rounds>=2000:break
 with(HERE/'bulk-cp.jsonl').open('a')as f:print(json.dumps({'period':p,'odd_midpoint_required':odd,'best_strands':best,'rounds':rounds,'seconds':round(time.monotonic()-start,3)}),file=f)

if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('periods',type=int,nargs='+');a.add_argument('--seconds',type=int,default=90);a.add_argument('--odd',action='store_true');a.add_argument('--goal',type=int,default=7);x=a.parse_args()
 for p in x.periods:run(p,x.seconds,x.odd,x.goal)
