import sys,json
from itertools import combinations,product
from math import prod
from fractions import Fraction
from pathlib import Path
import numpy as np
sys.path[:0]=['prior']
from rank6 import R,V
for f in ('triple_caps.json','pair20_caps.json'):
 for row in json.load(open(f)):
  s=frozenset(row['S']);i=int(row['m']==3);a=list(R[s]);assert a[i]==row['old'];a[i]=row['new'];R[s]=tuple(a)
from verify_mixed_pair_cert_min import J as mixed
for row in mixed['rows']:
 s=frozenset(row['S']);i=int(row['m']==3);a=list(R[s]);assert a[i]==row['old'];a[i]=row['new'];R[s]=tuple(a)
# Certified final-pair-ecm/receipt.json, 739315e3.
for pair,m,old,new in [((7,13),3,3,2),((7,17),3,3,1),((13,17),1,4,2),((17,19),1,5,2),((13,23),1,6,5)]:
 ss=frozenset(pair);i=int(m==3);v=list(R[ss]);assert v[i]==old;v[i]=new;R[ss]=tuple(v)
J={tuple(r['S']):r['rows'] for r in json.load(open('partial_incidence.json'))}
C={};opts={0:(0,),1:(1,),2:(2,),3:(1,2)}
for line in open('orientation-counts.txt'):
 q,b,c,*counts=map(int,line.split());assert len(counts)==25 and sum(counts)>0
 assert not any(counts[5*i+j] for i,j in product(range(5),repeat=2) if i==4 or j==4)
 C[q,b,c]={(i,j) for i,j in product(range(4),repeat=2) if counts[5*i+j]}
def cases(u,p,free):
 T=sorted((set(u)-set(free))&({7,13,19,23,29} if p==0 else {7,13,29}));out=set()
 for b,c in ([(0,3)] if p==0 else [(1,4),(2,5)]):
  for scenario in product(*(sorted(C[q,b,c]) for q in T)):
   a=set()
   for i in (0,1):a.update(product(*(opts[t[i]] for t in scenario)))
   out.add(tuple(sorted(a)))
 minimal=[]
 for a in sorted(out,key=lambda x:(len(x),x)):
  s=set(a)
  if not any(t<=s for t in minimal):minimal.append(s)
 return T,minimal

def solve(parity,u,free,k):
 U=63;ss=list(range(1,64));P=[s for s in ss if s.bit_count()==2];H=[s for s in ss if s.bit_count()>=3]
 supports={s:tuple(q for i,q in enumerate(u) if s>>i&1) for s in P+H};S=np.arange(1<<15,dtype=np.int64);bases=[0,3] if parity==0 else [1,2,4,5]
 A0={q:(q*q-max(sum(row[2][b][0] for row in J[q,]) for b in bases) if q in free else q) for q in u}
 B0={q:(q*q-max(sum(row[2][b][1] for row in J[q,]) for b in bases) if q in free else q) for q in u}
 ca={};cb={};R0={}
 for s in P+H:
  T=supports[s];F=tuple(q for q in T if q in free);d=prod(F);r,t=R[frozenset(T)];known=J.get(T,[]) if F else [];r1=[a for a in known if a[1]==1];t1=[a for a in known if a[1]==3];assert len(r1)<=r and len(t1)<=t
  def cap(a,i):return max((a[2] if len(F)==2 else a[3][str(F[0])])[b][i] for b in bases)
  ra=(r-len(r1))*d+sum(cap(a,0) for a in r1);rb=(r-len(r1))*d+sum(cap(a,1) for a in r1);tt=(t-len(t1))*d+sum(cap(a,2) for a in t1)
  assert 0<=ra<=r*d and 0<=rb<=r*d and 0<=tt<=t*d
  R0[s]=(ra,rb,tt)
 for i,s in enumerate(P):
  a,b,t=R0[s];d=(S>>(14-i))&1;ca[s]=a+t*d;cb[s]=b+t*(1-d)
 T,scenarios=cases(u,parity,free);table={}
 for loss in sorted(set().union(*scenarios)):
  A=A0.copy();B=B0.copy()
  for q,o in zip(T,loss):
   if o:(A if o==1 else B)[q]-=1
  grids=[];polys=[]
  for G,C0,phase in [(A,ca,0),(B,cb,1)]:
   g=[prod(G[q] for i,q in enumerate(u) if s>>i&1) for s in range(64)];assert 256*g[63]<2**63
   Q=[1]
   for W in ss:
    l=W&-W;z=Q[W^l]*g[l]
    for p in P:
     if p&l and p&W==p:z=z-C0[p]*Q[W^p]
    Q.append(z)
   for W in ss:
    if W.bit_count()<=4:
     assert sum((R0[h][phase]+R0[h][2])*(g[W]//g[h]) for h in P+H if h&W==h)<g[W],(parity,u,free,W)
   grids.append(g);polys.append(Q)
  ga,gb=grids;qa,qb=polys;N=ga[U]+gb[U];base=qa[U]+qb[U]
  gains={}
  for h in H:
   r,v,t=R0[h];a=qa[U^h];b=qb[U^h]
   gains[h]=(r*a+(v+t)*b+np.zeros_like(base),(r+t)*a+v*b+np.zeros_like(base))
  marg=[]
  for h in H:
   if h.bit_count()==3:
    j=U^h
    if h>j:continue
    one=np.maximum.reduce((*gains[h],*gains[j]));r,v,t=R0[h];x,y,w=R0[j]
    two=np.maximum.reduce([gains[h][i]+gains[j][l]-(r+i*t)*(x+l*w)-(v+(1-i)*t)*(y+(1-l)*w) for i,l in product(range(2),repeat=2)])
    assert np.all(two<=2*one) and np.all(two>=one)
    marg.extend([one,two-one])
   else:marg.append(np.maximum(*gains[h]))
  top=np.partition(np.array(marg),42-k,axis=0)[-k:];survive=int((base-top.sum(axis=0)).min());table[loss]=(N,survive)
 local=min(max(Fraction(table[x][1],table[x][0]) for x in scenario) for scenario in scenarios)
 return dict(parity=parity,U=u,free=free,k=k,minimum=str(local),rows=[dict(loss=x,N=n,survive=v) for x,(n,v) in table.items()])
if __name__=='__main__':
 # Exact previously failed fixed-digit tuples, using one free squared digit.
 targets=[[1,[7,11,13,17,23,31]],[1,[7,11,13,17,23,29]],[0,[7,11,13,19,23,29]],[0,[7,11,13,19,23,31]],[0,[7,11,13,19,29,31]],[0,[7,11,13,23,29,31]],[1,[7,11,13,19,23,29]],[1,[7,11,13,19,29,31]]]
 records=[solve(p,tuple(u),(11,),19+p) for p,u in targets]
 assert [r['minimum'] for r in records]==["5483952/239692775","4845753/220208072","397091/115995969","415994/255827593","1094317/46278133","2403453/196511294","48945/246114904","3023359/331720088"]
 assert [len(r['rows']) for r in records]==[4,14,146,46,65,46,14,14]
 for rows,name in [(records[:4],'hybrid_next_0_4.json'),(records[4:],'hybrid_next_4_9.json')]:
  Path(name).write_text(json.dumps(rows,sort_keys=True,separators=(',',':'))+'\n')
 print('positive',len(records))
