"""Verify original physical half tables and positive diagonal scaling of the full comparison matrix."""
from pathlib import Path
from fractions import Fraction as F
import json,sys,hashlib
import numpy as np
root=Path(sys.argv[1]);met=json.loads((root/'original.json').read_bytes());V=np.array(met['V'],dtype=np.int64);n=len(V);W=V.sum(1);G=np.array([[j>>i&1 for i in range(16)]for j in met['G']],dtype=np.int64);base=set(met['ids']);laws=met['laws'];q=np.array([m for _,m in met['mixture']]);p=int(q.sum());D=sum(int(t['mass']) for t in laws);assert D%p==0 and len(W)==14367
spec=sorted(base&{int(i)for t in laws for i in t['special']});ordinary=np.array(sorted(set(range(n))-set(spec)),dtype=int);Y=np.memmap(root/'rows.u16',dtype='<u2',mode='r',shape=(n,7,16))
for i in range(0,n,128):
 h=Y[i:i+128];assert (h.sum(2)==W[i:i+128,None]).all() and (h<=2*V[i:i+128,None]).all()
def actual(i,t):return np.array(t['special'].get(str(i),Y[i,t['origin']]),dtype=np.int64)
for i in spec:
 for t in laws:
  h=actual(i,t);assert min(h)>=0 and np.all(h<=2*V[i])and sum(h)==W[i]
class State:
 def __init__(self,path):
  o=json.loads(Path(path).read_bytes());self.label=o['mode'];self.keep=np.ones(n,dtype=bool);self.keep[o['omitted']]=False;self.scale=np.ones(n,dtype=np.int64);idx=set()
  for i,t in o['scale']:
   assert type(t)==int and t>0 and i not in idx and self.keep[i];idx.add(i);self.scale[i]=t
  self.slack=np.zeros(n,dtype=object);self.edges=0
 def record(self,a,b,coef,den):
  choose=self.keep[a]&self.keep[b];aa=a[choose];bb=b[choose];v=coef[choose].astype(object)*(D//den);self.edges+=len(v)
  np.add.at(self.slack,aa,v*self.scale[bb].astype(object));np.add.at(self.slack,bb,v*self.scale[aa].astype(object))
states=[State(path)for path in sys.argv[2:]];diag=np.zeros(n,dtype=object);z=Y[ordinary].astype(float);az=((z@G)*q[:,None]).reshape(len(ordinary),-1).T.copy();z=z.reshape(len(ordinary),-1)
# Binary64 multiplies and their partial sums are exact integers under this checked bound.
assert 29*p*int(max(W))**2<2**53
for i in range(0,len(ordinary),32):
 a=ordinary[i:i+32];s=4*p*W[a,None]*W[ordinary]-25*z[i:i+len(a)]@az
 d=s[np.arange(len(a)),np.arange(i,i+len(a))].astype(np.int64);diag[a]=d.astype(object)*(D//p)
 r,c=np.nonzero(s<0);u=a[r];v=ordinary[c];take=u>v;u=u[take];v=v[take];val=s[r[take],c[take]].astype(np.int64)
 assert (val==s[r[take],c[take]]).all()
 for st in states:st.record(u,v,val,p)
del z,az
def detail(i,j):return 4*D*int(W[i]*W[j])-25*sum(int(t['mass'])*int(actual(i,t)@G@actual(j,t))for t in laws)
for pos,i in enumerate(spec):
 diag[i]=detail(i,i)
 for j in spec[:pos]:
  h=detail(i,j)
  if h<0:
   for st in states:st.record(np.array([i]),np.array([j]),np.array([h],dtype=object),D)
 prices=np.zeros((7,16),dtype=object)
 for t in laws:prices[t['origin']]+=int(t['mass'])*(actual(i,t)@G).astype(object)
 for k in range(0,len(ordinary),128):
  j=ordinary[k:k+128];ncols=Y[j].reshape(len(j),-1).astype(object)
  s=4*D*int(W[i])*W[j].astype(object)-25*ncols@prices.reshape(-1)
  take=(s<0);v=j[take];neg=s[take]
  for st in states:st.record(np.full(len(v),i,dtype=int),v,neg,D)
ans=[]
for st in states:
 ids=np.flatnonzero(st.keep);co=diag*st.scale.astype(object)+st.slack
 assert all(int(co[i])>=0 for i in ids)
 zero=[int(i)for i in ids if co[i]==0];assert all(diag[i]==0 for i in zero)
 rates=[F(int(co[i]),D*int(W[i])**2*int(st.scale[i]))for i in ids if co[i]>0]
 total=sum(1/r for r in sorted(rates)[:16]);margin=F(1,200)/total if not zero else F(0)
 report=dict(mode=st.label,retained=len(ids),original_total=n,nonpositive_offdiagonal_pairs=st.edges,
  strictly_dominant_scalings=len(ids)-len(zero),zero_rows=zero,all_pair_count=len(ids)*(len(ids)+1)//2,
  positive_reciprocal_16_ceiling=-(-total.numerator//total.denominator),
  uniform_margin_lower='0' if not margin else str(F((margin*10**12).__floor__(),10**12)),
  catalog_sha256=hashlib.sha256((root/'rows.u16').read_bytes()).hexdigest())
 ans.append(report)
print(json.dumps(ans,indent=2))
