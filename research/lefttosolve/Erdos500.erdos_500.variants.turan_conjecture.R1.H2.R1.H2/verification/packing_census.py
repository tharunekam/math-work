"""Exhaustive small binary matrices, with replacement sampling on both sides."""
from itertools import combinations,product
from math import comb
from collections import Counter
import json,pathlib
N=n=3
rows=tuple(range(1<<n))
col_samples={q:tuple(product(range(n),repeat=q)) for q in (1,2,3)}
row_samples={m:tuple(product(range(N),repeat=m)) for m in (1,2,3)}
sortsets={k:tuple(set(j) for j in combinations(range(n),k)) for k in range(n+1)}
def trace(r,c):return sum(((r>>j)&1)<<i for i,j in enumerate(c))
def distance(a,b):return (a^b).bit_count()
count=Counter()
trace_table={(q,r):tuple(trace(r,c) for c in col_samples[q]) for q in col_samples for r in rows}
for m in row_samples:
 for q,cols in col_samples.items():
  for u,v in product(rows,repeat=2):
   exact=sum(a==b for a,b in zip(trace_table[q,u],trace_table[q,v]));assert exact==(n-distance(u,v))**q
   count['pair_collision_checks']+=1
for matrix in product(rows,repeat=N):
 count['matrices']+=1
 for m, tuples in row_samples.items():
  for d in (1,2,3):
   best=min(sum(all(distance(matrix[a],matrix[b])>=d for b in C) for a in range(N)) for k in range(m) for C in combinations(range(N),k))
   choices=[t for t in tuples if all(distance(matrix[t[i]],matrix[t[j]])>=d for i,j in combinations(range(m),2))]
   assert len(choices)>=best**m
   count['row_count_checks']+=1
   for q,cols in col_samples.items():
    joint=0
    for t in choices:
     good=0
     for ci,c in enumerate(cols):
      L=[trace_table[q,matrix[i]][ci] for i in t]
      if len(set(L))!=m:continue
      good+=1
      for k in range(q+1):
       if m<=sum(comb(q,j) for j in range(k)):continue
       witnesses=[J for J in combinations(range(q),k) if len({sum(((r>>j)&1)<<a for a,j in enumerate(J)) for r in L})==2**k]
       assert witnesses
       for J in witnesses:
        C=tuple(c[j] for j in J);assert len(set(C))==k
        assert len({trace(matrix[i],C) for i in t})==2**k
       count['shattered_sample_checks']+=1
     assert n**q <= good+m*m*(n-d)**q
     joint+=good;count['column_mass_checks']+=1
    assert joint>=best**m*max(0,n**q-m*m*(n-d)**q)
    count['joint_mass_checks']+=1
    if 2*m*m*(n-d)**q<=n**q:
     assert best**m*n**q<=2*joint;count['half_mass_checks']+=1
p=pathlib.Path('ops/w390-chart-packing-census.json');p.write_text(json.dumps({'host_rows':N,'host_columns':n,'tuple_sizes':[1,2,3],'hamming_separations':[1,2,3],'checks':dict(count)},indent=2,sort_keys=True)+'\n');print(dict(count))
