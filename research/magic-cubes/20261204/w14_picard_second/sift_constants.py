from pathlib import Path
from itertools import product
from math import prod
import re
import numpy as np
here=Path(__file__).resolve().parent
S=[2,3,5,7,13,17,19,37,73,191,199,379]
allv=np.indices([3]*len(S),dtype=np.int8).reshape(len(S),-1).T
E={1:allv,2:allv}
for row in (here/'constant_twists.log').read_text().splitlines():
    m=re.fullmatch(r'twist (\d+) p (\d+) zeta (\d+) tr (-?\d+) multiplicity \[(\d+), (\d+), (\d+)\]',row)
    if not m:continue
    e,p,w,tr,*mu=map(int,m.groups())
    chars={pow(w,i,p):i for i in range(3)}
    coeff=[chars[pow(q,-e*((p-1)//3),p)] for q in S]
    ok=np.array(mu,dtype=bool);v=E[e];sel=ok[(v@coeff)%3];E[e]=v[sel]
    if len(v)!=len(E[e]):print(e,p,len(E[e]))
for e,v in E.items():print('surviving classes',e,[prod(p**int(i) for i,p in zip(w,S)) for w in v])
