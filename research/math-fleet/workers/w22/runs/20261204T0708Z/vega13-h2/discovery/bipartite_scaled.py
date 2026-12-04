"""Exact-edge scaled crown estimates, evaluated numerically for discovery."""
from pathlib import Path
import json
import numpy as np
from analyze import m

ROOT=Path(__file__).resolve().parent
d=np.load(ROOT/'endpoint-discovery.npz');w=d['weights']
p=np.load(ROOT/'bipartite-pattern-discovery.npz')['patterns']
opt=np.load(ROOT/'bipartite-optimal-discovery.npz')
unique=np.unique(p[:,:2],axis=0)
iso=np.array([m.mask_vector(int(i)) for _,i in unique],dtype=float)
crown=np.array([m.mask_vector(int(s)^int(i)) for s,i in unique],dtype=float)
u=w@iso.T;z=w@crown.T;r=np.maximum(0,.5-u)
edges=[(i,j) for i in range(13) for j in range(i+1,13) if m.adj(i,j)]
edgeinc=np.array([[c[i]*c[j] for i,j in edges] for c in crown])
products=np.array([w[:,i]*w[:,j] for i,j in edges]).T
q=2*products@edgeinc.T
cost=np.where((u+z>=.5-1e-9)&(z>1e-10),q*(r/np.maximum(z,1e-12))**2,np.inf)
best=cost.min(axis=1);arg=cost.argmin(axis=1)
combined=np.minimum(best,opt['cost']);uncovered=np.flatnonzero(combined>.04+1e-9)
forms=np.array([f['coefficients'] for f in m.BASE_FORMS]);strict=(w@forms[13:34].T).min(axis=1)>1e-8
combinedcover=(cost<=.04+1e-9)
out={'scope':'Numerical discovery only; no exhaustive cover or proof.',
 'unique_supports':len(unique),'sample_count':len(w),'strict_independence_samples':int(strict.sum()),
 'strict_samples_complete_bipartite_covered':int((strict&opt['covered']).sum()),
 'scaled_covered':int((best<=.04+1e-9).sum()),'combined_covered':len(w)-len(uncovered),
 'combined_max_cost':float(combined.max()),
 'uncovered_samples':[{'index':int(i),'weights':w[i].tolist(),'best_bound':float(combined[i]),
                       'scaled_cost':float(best[i]),'support':[int(x) for x in unique[arg[i]]]} for i in uncovered],
 'newly_covered_samples':[{'index':int(i),'support':[int(x) for x in unique[arg[i]]],
                         'scaled_cost':float(best[i])} for i in np.flatnonzero((~opt['covered'])&(best<=.04+1e-9))]}
(ROOT/'bipartite-scaled-discovery.json').write_text(json.dumps(out,indent=2)+'\n')
np.savez_compressed(ROOT/'bipartite-scaled-discovery.npz',cost=best,support=arg,patterns=unique)
print(json.dumps({k:v for k,v in out.items() if not k.endswith('_samples')or k=='strict_independence_samples'}))
print(json.dumps(out['uncovered_samples'][:3]))
