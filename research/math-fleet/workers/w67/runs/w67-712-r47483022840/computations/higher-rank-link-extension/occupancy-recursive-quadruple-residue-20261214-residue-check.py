from itertools import combinations
from collections import Counter
from math import comb
count=0
for q,t in [(5,3),(5,4),(6,4)]:
 blocks=list(combinations(range(q),t));faces=list(combinations(range(q),t-1));idx={a:i for i,a in enumerate(faces)}
 edges=[[idx[a] for a in combinations(b,t-1)] for b in blocks]
 levels=[]
 for i in range(t-1):
  subs=list(combinations(range(q),i));inc=[[j for j,a in enumerate(faces) if set(c)<=set(a)] for c in subs];N=comb(q-i,t-1-i);s=t-i
  levels.append((i,inc,N,s))
 for mask in range(1<<len(blocks)):
  d=[0]*len(faces)
  for j,es in enumerate(edges):
   if mask>>j&1:
    for e in es:d[e]+=1
  U=sum(v==0 for v in d);D=sum(max(v-1,0) for v in d)
  for i,inc,N,s in levels:
   rho=N%s;sig=(-N)%s;w=comb(t-1,i)
   for js in inc:
    u=sum(d[j]==0 for j in js);e=sum(max(d[j]-1,0) for j in js)
    assert (N-u+e)%s==0
    assert u+e>=min(rho,sig)
    assert 2*u+3*e>=min(2*rho,3*sig)
   assert w*(2*U+3*D)>=comb(q,i)*min(2*rho,3*sig)
   count+=len(inc)
 print(q,t,1<<len(blocks))
print('local checks',count)
