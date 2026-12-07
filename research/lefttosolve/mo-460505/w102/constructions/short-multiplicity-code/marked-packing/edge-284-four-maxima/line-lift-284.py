import json
import numpy as np
from pathlib import Path
from itertools import combinations
from collections import Counter
Q=np.array([[i//3**j%3 for j in range(6)] for i in range(729)],dtype=np.int16)
opp=(-Q)%3@np.array([3**j for j in range(6)])
forms=np.array([i for i in range(1,729) if i<opp[i]])
I=(Q@Q[forms].T%3==0).astype(np.int16)
X=json.load(open("rank6-canonical-284.json"));Y=json.load(open("rank6-pivot-284.json"));blocks=json.load(open("templates-284.json"))[4]['blocks']
covered={tuple(sorted(pair)) for B in blocks for pair in combinations(B,2)}
stats=Counter();out=[]
for xdata,yd in zip(X,Y["rows"]):
 pts=xdata["points"];pairs=yd["outside_pivot_extra_pairs"];T=I[pts];H=T[:4].sum(0)
 weights=np.array([4]*4+[1]*9+[3]*3+[2]);assert len(weights)==len(pts)
 ward=weights@T;inside=sum(T[b].all(0) for b in blocks)
 line_count=sum(T[h]*T[x] for h in range(4) for x in range(4,len(pts)) if (h,x) not in covered)
 base=ward-2-3*inside-line_count; coef=3-H
 PP=np.array(pairs,dtype=int); optional=I[PP[:,0]]+I[PP[:,1]]
 rest=base+optional*coef
 keeps=np.all(rest>=0,axis=1);pair2=PP[keeps]
 out.append(pair2.tolist());stats.update(dict(all=len(PP),retained=len(pair2),local_lift=bool(len(pair2))))
print(stats)
Path("line-lift-284.json").write_text(json.dumps(dict(stats=stats,rows=out))+"\n")
