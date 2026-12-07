"""Verify the symmetrized physical seven-policy polarizations using exact integer sums."""
from fractions import Fraction as Q
from pathlib import Path
import numpy as np,json,sys
p=Path(sys.argv[1]);g=json.loads((p/'original.json').read_bytes());V=np.array(g['V'],dtype=np.int64);n=len(V);W=V.sum(1);q=np.array([z for _,z in g['mixture']]);D=2*int(sum(q));G=np.array([[(a>>k)&1 for k in range(16)]for a in g['G']],dtype=np.int64)
P=[5,4,3,2,1,0,7,6,12,11,10,9,8,13,14,15];assert np.array_equal(G[np.ix_(P,P)],G);H={tuple(r)for r in g['rows']};assert {tuple(r[k]for k in P)for r in H}==H
idmap={tuple(v):i for i,v in enumerate(V)};f=np.array([idmap[tuple(v[P])]for v in V]);assert np.array_equal(f[f],np.arange(n))
tab=np.memmap(p/'rows.u16',dtype='<u2',mode='r',shape=(n,7,16))
states=[]
for path in sys.argv[2:]:
 d=json.loads(Path(path).read_bytes());keep=np.ones(n,dtype=bool);keep[d['omitted']]=False;scale=np.ones(n,dtype=np.int64)
 for i,m in d['scale']:assert keep[i]and m>0;scale[i]=m
 states.append((d['mode'],keep,scale,np.zeros(n,dtype=object),[0]))
for j in range(0,n,100):
 z=tab[j:j+100];assert np.all(z.sum(2)==W[j:j+100,None]) and np.all(z<=2*V[j:j+100,None,:])
Z=tab.astype(float);A=((Z@G)*q[:,None]).reshape(n,-1);Z=Z.reshape(n,-1);Q1=A.T.copy();Q2=A[f].T.copy();diag=np.zeros(n,dtype=np.int64)
assert 29*D*int(max(W))**2<2**53
for a in range(0,n,24):
 k=np.arange(a,min(n,a+24));J=4*D*W[k,None]*W-25*(Z[k]@Q1+Z[f[k]]@Q2);diag[k]=J[np.arange(len(k)),k].astype(np.int64)
 b,c=np.nonzero(J<0);u=k[b];v=c;lo=u>v;w=J[b[lo],c[lo]].astype(np.int64);u=u[lo];v=v[lo]
 for _,ok,s,x,ct in states:
  ind=ok[u]&ok[v];i=u[ind];j=v[ind];z=w[ind].astype(object);np.add.at(x,i,z*s[j].astype(object));np.add.at(x,j,z*s[i].astype(object));ct[0]+=len(z)
ans=[]
for name,ok,s,x,cnt in states:
 k=np.flatnonzero(ok);slack=diag.astype(object)*s+x;assert all(slack[i]>0 for i in k)
 vals=sorted(Q(int(slack[i]),D*int(s[i])*int(W[i])**2)for i in k)
 suminv=sum(1/t for t in vals[:16]);margin=1/(200*suminv);floor=Q((margin*10**12).__floor__(),10**12)
 if name=='symmetric-strict':assert np.array_equal(ok,ok[f])
 ans.append(dict(region=name,certified=len(k),original=n,strictly_positive_rows=len(k),negative_offdiagonals=cnt[0],unordered_positions=len(k)*(len(k)+1)//2,strict_gap_lower=str(floor),certified_beta_upper=str(Q(1,50)-floor),reflection_union=int(np.count_nonzero(ok|ok[f]))))
print(json.dumps(ans,indent=2))
