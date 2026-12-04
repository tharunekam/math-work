"""Test the sharp complete-bipartite cost cap for each support pattern."""
from pathlib import Path
import json
import numpy as np
from analyze import m

ROOT=Path(__file__).resolve().parent
data=np.load(ROOT/'endpoint-discovery.npz');w=data['weights']
patterns=np.load(ROOT/'bipartite-pattern-discovery.npz')['patterns']
mat=lambda k:np.array([m.mask_vector(int(p[k])) for p in patterns],dtype=float)
u=w@mat(1).T;a=w@mat(2).T;b=w@mat(3).T
r=np.maximum(0,.5-u);big=np.minimum(np.maximum(a,b),r)
feasible=u+a+b>=.5-1e-9
cost=np.where(feasible,2*big*(r-big),np.inf)
best=np.min(cost,axis=1);arg=np.argmin(cost,axis=1)
covered=best<=.04+1e-9
cover=cost<=.04+1e-9
selected=[];remaining=covered.copy()
while remaining.any():
 counts=(cover&remaining[:,None]).sum(axis=0);j=int(np.argmax(counts));selected.append(j);remaining &= ~cover[:,j]
uncovered=np.flatnonzero(~covered);uncovered=uncovered[np.argsort(-best[uncovered])]
out={'scope':'Numerical structural witness discovery only; no full H2 proof.',
 'sample_count':len(w),'covered_count':int(covered.sum()),'uncovered_count':int((~covered).sum()),
 'max_best_complete_bipartite_cost':float(best.max()),'greedy_pattern_count':len(selected),
 'selected_patterns':[{'support':int(patterns[i][0]),'isolated':int(patterns[i][1]),'A':int(patterns[i][2]),'B':int(patterns[i][3])} for i in selected],
 'uncovered_samples':[{'index':int(i),'weights':w[i].tolist(),'bipartite_bound':float(best[i]),'optimal_endpoint_cost':float(data['costs'][i]),'best_pattern':[int(x) for x in patterns[arg[i]]]} for i in uncovered[:30]]}
(ROOT/'bipartite-optimal-discovery.json').write_text(json.dumps(out,indent=2)+'\n')
np.savez_compressed(ROOT/'bipartite-optimal-discovery.npz',covered=covered,cost=best,pattern=arg,selected=selected)
print(json.dumps({k:v for k,v in out.items() if k not in ['selected_patterns','uncovered_samples']}))
print(json.dumps(out['uncovered_samples'][:4]))
