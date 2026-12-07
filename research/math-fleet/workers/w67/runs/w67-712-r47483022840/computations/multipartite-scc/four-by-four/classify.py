"""Complete reduced strongly connected 4-by-4 bipartite tournaments."""
from itertools import combinations,permutations
from pathlib import Path
import json,sys
perms=list(permutations(range(4)))
def move(col,p):return sum((col>>p[i]&1)<<i for i in range(4))
def direct(columns):return sum(1<<c for c in columns)
def canonical(columns):
 transpose=tuple(sum(1<<j for j,c in enumerate(columns)if not(c>>i&1))for i in range(4))
 return min(direct(move(c,p)for c in t)for t in [columns,transpose]for p in perms)
out=[];allstrong=0;twins=0;seen=set();faces=list(combinations(range(8),3))
for cols in combinations(range(1,15),4):
 left=[sum(1<<j for j,col in enumerate(cols)if col>>i&1)for i in range(4)]
 if len(set(left))<4:twins+=1;continue
 rows=[mask<<4 for mask in left]+[15^col for col in cols]
 reach=[mask|1<<i for i,mask in enumerate(rows)]
 for k in range(8):
  for i in range(8):
   if reach[i]>>k&1:reach[i]|=reach[k]
 if reach!=[255]*8:continue
 allstrong+=1
 key=canonical(cols)
 if key in seen:continue
 seen.add(key)
 actual=tuple(i for i in range(1,15)if key>>i&1)
 assert len(actual)==4
 left=[sum(1<<j for j,col in enumerate(actual)if col>>i&1)for i in range(4)]
 right=[15^col for col in actual]
 squares=[]
 for i,j in combinations(range(4),2):
  for h,k in combinations(range(4),2):
   q=[left[i]>>h&1,left[i]>>k&1,left[j]>>h&1,left[j]>>k&1]
   if q[0]==q[3]and q[1]==q[2]and q[0]!=q[1]:
    squares.append([faces.index(x)for x in combinations([i,j,h+4,k+4],3)])
 out.append(dict(code=key,columns=actual,left=left,right=right,squares=squares))
out.sort(key=lambda x:x['code'])
print(json.dumps(dict(nonconstant_column_sets=1001,repeated_left_patterns=twins,strong_distinct_patterns=allstrong,reduced_types=len(out),types=out)))
