"""Recompute the quota marginals and sampled nonlinear certificates using fractions."""
from fractions import Fraction as Q
from pathlib import Path
from math import factorial, prod
import gzip, json, sys
p=Path(__file__).resolve().parent
saved=p/'saved'
a=json.loads((saved/'fixed-law-seed-12.json').read_text())
n=len(a['profile']); k=a['groups']; seg=a['seg']; w=a['w']; U=10**7
assert n==52 and k==[18,8,8,18] and seg==[g for g,v in enumerate(k) for _ in range(v)]
P=int(json.loads((p/'references-input.json').read_text())['natural']['naturalPermanent'])
B0=[[sum(w[j]*a['profile'][abs(i-j)] for j in range(n) if seg[j]==g) for g in range(4)] for i in range(n)]
from collections import defaultdict
def step(row,b):
 out=defaultdict(int)
 for counts,v in row.items():
  for g in range(4):
   if counts[g]<k[g]:
    t=list(counts);t[g]+=1;out[tuple(t)]+=v*b[g]
 return out
fw=[{(0,0,0,0):1}]
for b in B0:fw.append(step(fw[-1],b))
Z=fw[-1][tuple(k)];back={(0,0,0,0):1};mu=[None]*n
for i in reversed(range(n)):
 m=[]
 for g in range(4):
  coefficient=sum(v*back.get(tuple(k[h]-t[h]-(h==g) for h in range(4)),0) for t,v in fw[i].items())
  m.append(Q(coefficient*B0[i][g],Z))
  lo,hi,b0=a['all'][4*i+g]
  assert lo==int(U*m[g]) and hi== -(-U*m[g]//1) and b0==B0[i][g]
 assert sum(m)==1;mu[i]=m;back=step(back,B0[i])
assert back[tuple(k)]==Z and all(sum(row[g] for row in mu)==k[g] for g in range(4))
ratio=Q(Z*prod(factorial(v) for v in k),P*prod(w)*prod(v**v for v in k))
s=(ratio-1)/(ratio+1);assert abs(s)<Q(1,4)
logsum=2*sum(s**(2*h+1)/(2*h+1) for h in range(9))
err=2*abs(s)**19/(19*(1-s*s));assert (logsum-err)*U>=a['base'] and (logsum+err)*U<a['base']+1
def certificate(f):
 cols=[Q(0)]*n;floor=[Q(0)]*4
 lower=logsum-err
 for i in range(n):
  row=[f[abs(i-j)]*w[j] for j in range(n)]
  for g in range(4):
   js=[j for j in range(n) if seg[j]==g];b=sum(row[j] for j in js);v=Q(b,B0[i][g])-1
   lower+=mu[i][g]*(v-v*v/(2*(1+min(0,v))))
   c=mu[i][g]/b
   floor[g]+=c*min(row[j] for j in js)
   for j in js:cols[j]+=c*row[j]
 for j,v in enumerate(cols):
  d=1-v;assert d>=-floor[seg[j]];lower-=d*d/floor[seg[j]]
 return lower
def check(L):
 stem='edge' if 56<=L<=66 else 'local'
 name=f'{stem}-{L}'
 packet=json.loads((saved/f'fixed-{name}.json').read_text())
 assert packet['unproved']==0 and sum(packet['counts'][1:])==0
 count=packet['seen'];tested=0;worst=None
 with gzip.open(saved/f'enum-{name}.out.gz','rt') as stream:
  for i,line in enumerate(stream):
   if i not in (0,count-1) and i%8191!=311:continue
   f=list(range(n))
   for change in line.split(' ')[0].strip(',').split(','):
    if change:d,j=map(int,change.split(':'));f[d]=j
   assert sorted(f)==list(range(n)) and sum((d-j)**2 for d,j in enumerate(f))==L
   bound=certificate(f);assert bound*U>=packet['positiveLogFloor'] and 256*n*n*bound>L
   b=bound*U//1;worst=b if worst is None else min(worst,b);tested+=1
 return dict(L=L,seen=count,sampled=tested,lowerUnits=worst)
if __name__=='__main__':
 out=[check(int(v)) for v in sys.argv[1:]]
 print(json.dumps(dict(n=n,exactReference=True,unit=U,rows=out),separators=(',',':')))
