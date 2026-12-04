"""Choose between proving an original leaf once and proving an individual intersection with its reversal."""
import argparse
from hashlib import sha256
from pathlib import Path
import json
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import lil_matrix

p=argparse.ArgumentParser(description=__doc__)
for key in ("manifest","cores","trees","out"):p.add_argument(key,type=Path)
a=p.parse_args()
case={x["node"]:x for x in json.loads(a.manifest.read_bytes())["cases"]}
names=sorted(case);idx={n:i for i,n in enumerate(names)}
pairs={}; edges=[]
for line in a.cores.read_text().splitlines():
    n,m,leaves,uses,*core=line.split()
    edges.append((n,m));pairs[n,m]={"rows":int(leaves),"uses":int(uses),"clauses":len(core)}
tree_choices={(v[0],v[1]):min(int(v[2]),int(v[3])) for v in map(str.split,a.trees.read_text().splitlines())}
assert len(pairs)==1899 and all(tree_choices[e]==pairs[e]["rows"]-1 for e in edges)
costs={
  "work":(lambda c:c["shared_core_clauses"]*(c["verification"]["branches"]+1), lambda c:c["rows"]*c["clauses"]),
  "source":(lambda c:c["shared_core_clauses"]+c["verification"]["branches"]+1, lambda c:c["rows"]+c["clauses"]),
  "decisions":(lambda c:1+c["verification"]["branches"],lambda c:c["rows"]),
  "only_unit_pairs":(lambda c:c["shared_core_clauses"]*(c["verification"]["branches"]+1),lambda c:c["clauses"] if c["rows"]==1 else 1000000000)}
M=lil_matrix((len(edges),len(names)+len(edges)))
for j,(n,m) in enumerate(edges):
    M[j,idx[n]]=M[j,idx[m]]=M[j,len(names)+j]=1
constraint=LinearConstraint(M.tocsr(),1,np.inf)
results={}
for objective,(ch,ph) in costs.items():
    weights=np.array([ch(case[n]) for n in names]+[ph(pairs[e]) for e in edges])
    res=milp(weights,integrality=np.ones(len(weights)),bounds=Bounds(0,1),constraints=constraint,options={"mip_rel_gap":0.001,"time_limit":35})
    if res.x is None:continue
    keep={n for n,i in idx.items() if res.x[i]>0.5}
    rest=[e for e in edges if e[0] not in keep and e[1] not in keep]
    assert all(res.x[len(names)+i]>.5 for i,e in enumerate(edges) if e in rest)
    s={"leaf_count":len(keep),"pair_count":len(rest),"unit_pairs":sum(pairs[e]["rows"]==1 for e in rest),
       "decisions":sum(case[n]["verification"]["branches"] for n in keep)+sum(pairs[e]["rows"]-1 for e in rest),
       "clause_memberships":sum(case[n]["shared_core_clauses"] for n in keep)+sum(pairs[e]["clauses"] for e in rest),
       "work_proxy":sum(costs["work"][0](case[n]) for n in keep)+sum(costs["work"][1](pairs[e]) for e in rest),
       "relative_gap":res.mip_gap,"selected":sorted(keep),"pair_exceptions":[list(e) for e in rest]}
    results[objective]=s
    print(objective,{k:v for k,v in s.items() if k not in ("selected","pair_exceptions")},flush=True)
a.out.write_text(json.dumps({"original_leaf_count":150,"pair_count":len(edges),"pair_tree_total_decisions":sum(tree_choices.values()),
     "pair_tree_terminal_conflicts":sum(v["rows"] for v in pairs.values()),"pair_tree_reason_applications":sum(v["uses"] for v in pairs.values()),
     "pair_core_total_clause_memberships":sum(v["clauses"] for v in pairs.values()),"pair_tree_sha256":sha256(a.trees.read_bytes()).hexdigest(),
     "pair_core_sha256":sha256(a.cores.read_bytes()).hexdigest(),"objectives":results},indent=2)+"\n")
