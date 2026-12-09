"""Integer rank certificate for the ternary cubic 3x(y²+z²)."""
from itertools import permutations,combinations_with_replacement
from collections import defaultdict
import json
from pathlib import Path
from quartic_symbol import determinant
def matrix(n, weights):
 T=defaultdict(list)
 for triple,w in weights.items():
  for a,b,c in set(permutations(triple)):T[a].append((b,c,w))
 indices=range(n)
 rows=[(r,h) for r in indices for h in combinations_with_replacement(indices,4)]
 cols=[(l,h) for l in indices for h in combinations_with_replacement(indices,3)]
 sr={k:i for i,k in enumerate(rows)}
 A=[[0]*len(cols) for _ in rows]
 for col,(a,triple) in enumerate(cols):
  for b,c,r in set(permutations(triple)):
   for i,j,v in T[r]:A[sr[i,tuple(sorted([a,b,c,j]))]][col]+=2*v
   for i,j,v in T[a]:A[sr[r,tuple(sorted([i,j,b,c]))]][col]+=5*v
   for i,j,v in T[c]:A[sr[r,tuple(sorted([a,b,i,j]))]][col]-=4*v
 return rows,cols,A

def radial_generator(l,i,j,k):
    triple=(i,j,k)
    if l==0:
        if triple==(0,0,0): return -6
        if i==0 and j==k and j!=0: return -12
        return 0
    if i==j==0: return -3*(k==l)
    if i>0: return 8*((l==i and j==k)+(l==j and i==k)+(l==k and i==j))
    return 0

if __name__=='__main__':
    rows,cols,A=matrix(3,{(0,1,1):1,(0,2,2):1})
    j=[radial_generator(l,*t) for l,t in cols]
    assert j[0]==-6 and all(sum(x*y for x,y in zip(row,j))==0 for row in A)
    packet=json.loads(Path(__file__).with_name('radial-ternary.json').read_text())
    rs,cs=packet['rows'],packet['columns']
    assert len(rows)==45 and len(cols)==30 and len(set(rs))==len(set(cs))==29
    assert determinant([[A[r][c] for c in cs] for r in rs])==packet['determinant']!=0
    print(json.dumps({'symbol_dimensions':[45,30], 'rank':29,
                      'minor_determinant':packet['determinant'],
                      'normalized_axial_derivative':j[0]},indent=2))
