"""Constructive obstruction to the archived rank-cap-only abstract model.
No claim about actual Fibonacci fibers or newer rank bounds."""
from itertools import combinations, product, permutations
from math import prod
import json
U=(7,11,13,17,23,31)
CAPS=[(2, 3), (1, 3), (3, 4), (3, 6), (3, 7), (3, 5), (2, 4), (4, 10), (8, 12), (4, 8), (6, 11), (8, 15), (8, 15), (10, 20), (14, 27), (15, 29), (20, 38), (27, 52), (37, 70), (24, 46), (32, 63), (44, 84), (43, 83), (58, 111), (79, 151), (39, 76), (53, 102), (72, 138), (71, 135), (95, 182), (129, 247), (84, 161), (113, 217), (154, 295), (203, 389), (223, 427), (302, 580), (408, 781), (399, 766), (538, 1031), (731, 1402), (476, 912), (641, 1229), (871, 1671), (1151, 2207), (778, 1495), (1049, 2016), (1426, 2742), (1883, 3621), (2245, 4319), (4345, 8368), (5862, 11293), (7974, 15369), (10537, 20314), (12569, 24237), (20641, 39823), (134232, 252906)]
R=dict(zip((frozenset(S) for k in range(2,7) for S in combinations(U,k)),CAPS))
W=((0,1,2,3,1,0),(3,0,0,0,8,0),(1,4,0,1,5,2),(1,4,7,0,3,2),(6,1,2,4,0,10),(15,0,5,9,2,0))
assert all(sum(w)==q and w[i]==0 and min(w)>=0 for i,(w,q) in enumerate(zip(W,U)))
N=prod(U); rows=[]
for k in range(2,7):
 for S in combinations(range(6),k):
  # Independent counting: directly enumerate neighbor-choice functions
  # on S and retain those which form one cycle using exactly S.
  count=0
  for values in product(*[tuple(j for j in S if W[i][j]) for i in S]):
   f=dict(zip(S,values));v=S[0];seen=set()
   while v not in seen:seen.add(v);v=f[v]
   if v==S[0] and len(seen)==k:count+=prod(W[i][f[i]] for i in S)
  # A separate cyclic-permutation formula gives the same number.
  formula=sum(prod(W[a][b] for a,b in zip((S[0],)+t,t+(S[0],))) for t in permutations(S[1:]))
  assert count==formula
  r,t=R[frozenset(U[i] for i in S)];shared=min(r,count);exclusive=count-shared
  assert shared<=r and 2*exclusive<=t
  rows.append(dict(S=[U[i] for i in S],mask=sum(1<<i for i in S),cycle_cells=count,period2D_cap=r,period6D_cap=t,period2D_used=shared,period6D_used=2*exclusive))
# Each tuple of neighbor choices describes a product block, and every
# functional graph without self-loops has at least one directed cycle.
# Independently exhaust all nonempty blocks and accumulate their volume.
active={x['mask'] for x in rows if x['cycle_cells']};weighted=blocks=0
for f in product(*[tuple(j for j in range(6) if W[i][j]) for i in range(6)]):
 found=False
 for start in range(6):
  seen={};v=start
  while v not in seen:seen[v]=len(seen);v=f[v]
  cyc=sum(1<<u for u,t in seen.items() if t>=seen[v]);assert cyc.bit_count()>=2
  if cyc in active:found=True;break
 assert found;blocks+=1;weighted+=prod(W[i][f[i]] for i in range(6))
assert weighted==N
high=sum(len(x['S'])>=3 and x['cycle_cells']>0 for x in rows);pair=sum(len(x['S'])==2 and x['cycle_cells']>0 for x in rows)
assert high==34
receipt=dict(U=U,W=W,grid_per_phase=N,neighbor_blocks=blocks,weighted_coverage=weighted,nonempty_pairs=pair,nonempty_higher_supports=high,rows=rows,scope='Archived c82f0716/3ca6c196 rank cap input only; abstract cylinders, not actual Fibonacci fibers; no current remote rank claim')
open('cycle_cover_receipt.json','w').write(json.dumps(receipt,indent=2)+'\n')
print('PASS exact abstract covering of both full grids:',N,'cells each;',blocks,'weighted blocks;',pair,'pair groups;',high,'higher groups;',len(rows),'checked budgets')
