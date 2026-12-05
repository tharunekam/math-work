"""Exhaust all anchor subsets for small instances of both palette constructions."""
from pathlib import Path
from itertools import combinations
from hashlib import sha256
import json
D=Path(__file__).resolve().parent
def check(X,k,formula,excluded):
 n=len(X);edges=[[0]*n for _ in X]
 for a,b in combinations(range(n),2):
  x=formula(X[a],X[b]);assert 0<=x<k
  edges[a][b]=edges[b][a]=1<<x
 assert len({edges[a][b] for a,b in combinations(range(n),2)})==k
 seen=[0]*(1<<n);allcounts=set()
 for U in range(1<<n):
  if U:
   bit=U&-U;i=bit.bit_length()-1;T=U-bit;S=T;v=seen[T]
   while S:
    l=S&-S;v|=edges[i][l.bit_length()-1];S-=l
   seen[U]=v
  x=seen[U].bit_count();allcounts.add(x)
  for s in (0,1):
   total=1+x+(s if U else 0)
   assert all(total!=target+1+s for target in excluded)
 return {'k':k,'anchors':n,'subsets':1<<n,'internal_palette_sizes':sorted(allcounts)}
cyc=[check(list(range(k)),k,lambda a,b,k=k:(a+b)%k,[2]) for k in range(3,15)]
ordered=[]
for k in range(5,32):
 n=(k+1)//2
 A=list(range(n+1)) if k%2 else [*range(n),n+1]
 ordered.append(check(A,k,lambda a,b:a+b-1,[2,4]))
out={'cyclic':cyc,'ordered':ordered,'subsets_checked':sum(x['subsets'] for x in cyc+ordered)}
(D/'small-enumeration.json').write_text(json.dumps(out,indent=2)+'\n')
print(out['subsets_checked'],sha256((D/'small-enumeration.json').read_bytes()).hexdigest())
