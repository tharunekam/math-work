from itertools import combinations
import json,sys
import numpy as np
from scipy.optimize import Bounds, LinearConstraint,milp
from scipy.sparse import csc_matrix
n=int(sys.argv[1]); mode=sys.argv[2]; cap=float(sys.argv[3]) if len(sys.argv)>3 else 60
edges=[(x,i) for i in range(n) for x in range(1<<n) if not (x>>i)&1]
ei={ed:k for k,ed in enumerate(edges)}
faces=[tuple(ei[e] for e in ((x,i),(x^(1<<j),i),(x,j),(x^(1<<i),j)))
       for i,j in combinations(range(n),2) for x in range(1<<n) if not x&((1<<i)|(1<<j))]
t=np.zeros((len(faces),len(edges)))
for a,f in enumerate(faces):
    t[a,list(f)]=1
lb=np.zeros(len(edges));ub=np.ones(len(edges))
if mode=='empty':ub[list(faces[0])]=0
r=milp(-np.ones(len(edges)),integrality=np.ones(len(edges)),bounds=Bounds(lb,ub),
       constraints=LinearConstraint(csc_matrix(t),1 if mode=="cover" else 0,3),
       options={'time_limit':cap,'mip_rel_gap':0})
d={'n':n,'mode':mode,'status':int(r.status),'message':r.message,'nodes':int(r.mip_node_count) if r.mip_node_count is not None else None}
if r.x is not None:
    selected=[k for k,x in enumerate(r.x) if x>.5]
    census=[sum(k in selected for k in f) for f in faces]
    assert max(census)<=3 and (mode!='cover' or min(census)>=1) and (mode!='empty' or census[0]==0)
    d.update(primal=len(selected), mask=hex(sum(1<<k for k in selected)), empty=census.count(0),dual=float(-r.mip_dual_bound))
print(json.dumps(d))
