"""Check CP attachment on all real score89 literals, with every optional flag fixed."""
import hashlib,json,sys
from pathlib import Path
HERE=Path(__file__).parent
sys.path.insert(0,str(HERE.parent/'search/solver-deps'))
from ortools.sat.python import cp_model
from direct_triangle_automata import load,attach,DEFAULT
m=cp_model.CpModel();p=load();flags={tuple(e):m.new_bool_var('') for e in p['edges']};del p
r=json.loads((HERE.parent/'search/C181-direct-long.incumbent.json').read_bytes());on=set(map(tuple,r['direct_edges']))
for e,b in flags.items():m.add(b==int(e in on))
stats=attach(m,flags);validation=m.validate();assert not validation,validation
s=cp_model.CpSolver();s.parameters.num_search_workers=1;s.parameters.max_time_in_seconds=45;status=s.solve(m)
assert status in (cp_model.OPTIMAL,cp_model.FEASIBLE),s.status_name(status)
print(json.dumps({'actual_candidate_score':r['score'],'selected_optional_arcs':len(on),'model_validation':validation,'full_attachment_status':s.status_name(status),
  'seconds':s.wall_time,'stats':stats,'automata_sha256':hashlib.sha256(DEFAULT.read_bytes()).hexdigest()},indent=2))
