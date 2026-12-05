"""Tight tagged DIMACS encoding of the original 204-cell progression constraints."""
from pathlib import Path
n=204
clauses=[]
def red(i):return 2*i+1
def ge(i,k):return 2*(18*i+k)+2
for d in range(1,n):
 for a in range(n):
  if a+2*d<n:clauses.append([-red(a+j*d) for j in range(3)])
for d in range(1,n):
 for a in range(n):
  if a+16*d<n:clauses.append([red(a+j*d) for j in range(17)])
for i in range(n+1):
 clauses.append([ge(i,0)])
 for k in range(17):
  if i<k+1:clauses.append([-ge(i,k+1)])
  clauses.append([-ge(i,k+1),ge(i,k)])
for i in range(n):
 for k in range(17):
  x=red(i);a=ge(i,k+1);b=ge(i,k);y=ge(i+1,k+1)
  clauses.extend([[-a,y],[-b,-x,y],[-y,a,b],[-y,a,x]])
clauses.append([-ge(n,17)])
for s in range(n-16):
 for k in range(17):clauses.append([-ge(s,k),ge(s+17,k+1)])
f=Path('typed204.cnf')
f.write_text(f'p cnf {ge(n,17)} {len(clauses)}\n'+''.join(' '.join(map(str,r))+' 0\n' for r in clauses))
assert len(clauses)==32414 and f.stat().st_size==558872
print(len(clauses),ge(n,17),f.stat().st_size)
