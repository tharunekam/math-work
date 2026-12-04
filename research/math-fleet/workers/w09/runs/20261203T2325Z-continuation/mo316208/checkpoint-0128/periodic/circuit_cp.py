from pathlib import Path
from fractions import Fraction
import sys,json,time,argparse,importlib.util
sys.path.insert(0,'/tmp/oma-w09-cpsat')
from ortools.sat.python import cp_model
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('periodic_search',HERE/'search.py')
module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
build=module.build

def run(p,seconds):
 start=time.monotonic(); ids,tiles=build(p,70,4)
 model=cp_model.CpModel(); vs=[model.new_bool_var(f't{i}') for i in range(len(tiles))]
 arcs=[(a%p,b%p,vs[i]) for i,t in enumerate(tiles) for a,b in t['edges']]
 model.add_circuit(arcs)
 model.add(sum(v*t['shift'] for v,t in zip(vs,tiles))==p)
 solver=cp_model.CpSolver();solver.parameters.num_search_workers=1
 solver.parameters.max_time_in_seconds=seconds;solver.parameters.random_seed=71
 status=solver.solve(model)
 rec={'period':p,'solver':'OR-Tools CP-SAT','status':solver.status_name(status),'tiles':len(tiles),'seconds':round(time.monotonic()-start,3),'branches':solver.num_branches,'conflicts':solver.num_conflicts}
 if status in (cp_model.FEASIBLE,cp_model.OPTIMAL):
  selected=[t for v,t in zip(vs,tiles) if solver.value(v)];es=[e for t in selected for e in t['edges']]
  assert len(es)==p and len({a%p for a,b in es})==len({b%p for a,b in es})==p
  for s in {a+b for a,b in es}:assert sum((Fraction(1,a-b) for a,b in es if a+b==s),Fraction())==0
  nxt={a%p:b%p for a,b in es};lift={a%p:b-a for a,b in es};walk=[];x=0
  while x not in walk:walk.append(x);x=nxt[x]
  assert len(walk)==p and x==0 and sum(lift.values())==p
  rec.update(edges=es,tiles_selected=[t['edges'] for t in selected],jumps=[lift[j] for j in range(p)],cycle=walk,winding=1,exact_rational_checked=True,full_root_solution=False)
  (HERE/f'circuit-candidate-{p}.json').write_text(json.dumps(rec,indent=2)+'\n')
 print(json.dumps(rec),flush=True)
 with (HERE/'circuit-cp.jsonl').open('a') as f:print(json.dumps(rec),file=f)

if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('period',type=int,nargs='+');a.add_argument('--seconds',type=int,default=45);s=a.parse_args()
 for p in s.period:run(p,s.seconds)
