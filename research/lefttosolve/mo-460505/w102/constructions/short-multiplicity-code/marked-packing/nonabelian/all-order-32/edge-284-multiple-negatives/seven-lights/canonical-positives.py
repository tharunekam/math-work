from pathlib import Path
import numpy as np
from itertools import permutations,product
from collections import Counter,defaultdict
import json,runpy
rr=runpy.run_path('orthogonal-negatives.py')['rr']
L=json.load(open('layouts.json'));groups={}
for idx,s in enumerate(L[:8]):
 B=s['blocks'];E=[tuple(b[:2]) for b in B];ends=[tuple(i for i,b in enumerate(B) if j in b[2:])for j in range(6,13)]
 groups[idx]=[]
 for p in permutations(range(6)):
  em=[E.index(tuple(sorted((p[a],p[b]))))for a,b in E]
  light=[tuple(sorted(em[j] for j in e))for e in ends]
  if set(light)==set(ends):groups[idx].append(list(p)+[6+ends.index(z)for z in light])
sg=np.array([(1,*s)for s in product((1,2),repeat=6)],dtype=np.int16);pw=(3**np.arange(7)).astype(np.int16)
rep=defaultdict(list);rows=[]
for i,line in enumerate(open('positive-gram-frontier.txt')):
 sh,word,d,r,*x=map(int,line.split());X=np.array([[v//3**j%3 for v in x]for j in range(7)],dtype=np.int16);best=None
 for p in groups[sh]:
  V=X[:,p];piv,_=rr(V);assert len(piv)==7
  _,O=rr(np.hstack([V[:,piv],np.eye(7,dtype=np.int16)]))
  Z=(sg[:,:,None]*(O[:,7:]@V)[None,:,:])%3
  vals=np.minimum((Z*pw[None,:,None]).sum(axis=1),((-Z%3)*pw[None,:,None]).sum(axis=1))
  q=min(map(tuple,vals))
  if best is None or q<best:best=q
 rep[(sh,r,best)].append(i);rows.append(line.strip())
ids=[v[0]for v in rep.values()]
print('orbits',Counter((k[0],k[1]) for k in rep),'total',len(rep))
Path('positive-core-orbits.json').write_text(json.dumps(list(rep.values()))+'\n')
Path('representative-ids.txt').write_text(' '.join(map(str,ids))+'\n')
