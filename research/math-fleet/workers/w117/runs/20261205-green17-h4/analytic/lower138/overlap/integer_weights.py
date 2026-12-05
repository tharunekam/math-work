from pathlib import Path
from itertools import chain
import json
d=Path(__file__).resolve().parent;raw=[tuple(map(int,s.split())) for s in (d/'exact102-native.txt').read_text().splitlines()]
E={b+i for b in (0,17,34) for i in range(3)}
S=sorted({tuple(p-37 for p in r if p>=37) for r in raw if not set(r)&E and sum(p<17 for p in r)==1 and sum(17<=p<34 for p in r)==1})
w=[1290,1290,1290,1290,1290,1290,1255,1258,1125,1051,1142,1155,898,1051,1125,742,442,196,149,403,169,196,208,184,482,600,208,184,228,403,208,-307]
def calc(v):
 a=v+[0]+[-j for j in reversed(v)];return [sum(a[i] for i in s) for s in S]
for k in range(1,34):
 v=[round(q*k/1290) for q in w];scores=calc(v)
 if min(scores)>0:print('quick',v,min(scores),max(scores),flush=True);break
from scipy.optimize import milp,LinearConstraint,Bounds
import numpy as np
M=np.array([[int(k in s)-int(64-k in s) for k in range(32)] for s in S])
for limit in (1,2,3,4):
 r=milp(np.ones(32),integrality=np.ones(32),bounds=Bounds(-limit,limit),constraints=LinearConstraint(M,np.ones(len(S)),np.full(len(S),np.inf)),options={'time_limit':20,'mip_rel_gap':0.8})
 if r.x is None:print('limit',limit,'status',r.status,flush=True);continue
 v=[int(round(i)) for i in r.x];scores=calc(v);assert min(scores)>0
 print('integer',limit,v,min(scores),max(scores),flush=True);break
