"""Verify the two abstract fifteen-support obstructions with Python integers."""
from rank_inputs import V,R,prod,combinations
import json
for parity,row in enumerate(json.load(open('balanced15.json'))):
 U=frozenset(row['U']); A={int(q):v for q,v in row['A'].items()};B={int(q):v for q,v in row['B'].items()}
 E=dict(zip(V,((1,0,1,0,1,1,1,0),(1,0,1,0,0,0,1,0))[parity]))
 assert set(A)==set(B)==U
 assert all(A[q]+B[q]==2*q-E[q] and min(A[q],B[q])>=q-E[q] and max(A[q],B[q])<=q for q in U)
 x={frozenset(s):a for s,a in row['supports']}
 assert len(x)==30 and sum(len(s)==2 for s in x)==15
 assert all(s<=U and 2<=len(s)<=6 and 0<=a<=R[s][1] for s,a in x.items())
 z=[]
 for phase,g in enumerate((A,B)):
  c={s:R[s][0]+(a if phase==0 else R[s][1]-a) for s,a in x.items()}
  assert all(v<=prod(g[q] for q in s) for s,v in c.items())
  val=prod(g.values())
  for k in range(1,4):
   for T in combinations(c,k):
    W=frozenset().union(*T)
    if len(W)==sum(map(len,T)):val+=(-1)**k*prod(c[s] for s in T)*prod(g[q] for q in U-W)
  z.append(val)
 assert z==row['polynomial_counts'] and max(z)<0
 print('abstract cap obstruction',parity,sorted(U),z)
