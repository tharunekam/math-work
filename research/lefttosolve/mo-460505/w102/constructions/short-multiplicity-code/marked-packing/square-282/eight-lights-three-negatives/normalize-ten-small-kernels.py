import hashlib,json
from pathlib import Path
from itertools import product
from collections import Counter
import numpy as np
def RREF(rows):
 r=rows.copy();p=0
 for j in range(r.shape[1]):
  ij=np.flatnonzero(r[p:,j]%3)
  if not len(ij):continue
  z=p+ij[0];r[[p,z]]=r[[z,p]];r[p]=r[p]*r[p,j]%3
  for i in range(len(r)):
   if i!=p:r[i]=(r[i]-r[i,j]*r[p])%3
  p+=1
 return r
pw=3**np.arange(10)
def vec(a,n):return a//pw[:n]%3
def quot(a,b,n):
 A=vec(a,n);j=np.flatnonzero(A)[0];B=(vec(b,n)-A[j]*vec(b,n)[j]*A)%3
 t=int(np.delete(B,j)@pw[:n-1]);return min(t,int((-np.delete(B,j)%3)@pw[:n-1]))
def lift(b,a,n):
 j=int(np.flatnonzero(vec(a,n))[0]);return int(np.insert(vec(b,n-1),j,0)@pw[:n])
seen={};ct=Counter()
for p in sorted(Path('.').glob('rank-nine-layout-*-six.tsv')):
 for line in p.read_text().splitlines():
  i,s,a,b,c,x,*X=map(int,line.split());bb=quot(a,b,10);cc=quot(bb,quot(a,c,10),9)
  v=lift(lift(lift(x,cc,8),bb,9),a,10);r=RREF(np.array([vec(t,10) for t in [a,b,c,v]]));key=(i,s,*(int(b@pw) for b in r))
  ct[i,s]+=1;seen.setdefault(key,(i,s,6,*key[2:],*X))
result=''.join(' '.join(map(str,seen[k]))+'\n' for k in sorted(seen));Path('ten-small-kernel-positives.tsv').write_text(result)
report={str(k):dict(lifts=v,distinct_kernels=sum(x[:2]==k for x in seen)) for k,v in sorted(ct.items())}
record=dict(signed_results=report,distinct=len(seen),sha256=hashlib.sha256(result.encode()).hexdigest())
Path('rank-nine-small-normalized.json').write_text(json.dumps(record,separators=(',',':'))+'\n');print(record)
