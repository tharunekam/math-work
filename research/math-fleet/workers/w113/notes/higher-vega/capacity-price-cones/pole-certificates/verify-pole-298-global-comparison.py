"""Recompute all finite physical law comparisons on a 12,131-ray region of original C298."""
from pathlib import Path
from fractions import Fraction
import json,subprocess,sys,hashlib
import numpy as np
ROOT=Path(__file__).resolve().parent
p=Path(sys.argv[1]);original=json.loads((p/'original.json').read_bytes())
manifest=json.loads((ROOT/'pole-298-global-physical.json').read_bytes())
g=list(map(int,original['G']));G=np.array([[g[i]>>j&1 for j in range(16)]for i in range(16)],dtype=np.int64)
V=np.asarray(original['V'],dtype=np.int64);W=V.sum(1);n=len(W);m=original['mixture'];prob=np.array([p for k,p in m]);u=int(prob.sum());laws=original['laws'];D=sum(int(t['mass'])for t in laws)
assert n==manifest['original_generators']==14367 and len(m)==7 and np.array_equal(G,G.T)
Y=np.memmap(p/'rows.u16',mode='r',dtype='<u2',shape=(n,7,16))
for i in range(0,n,80):
 H=np.asarray(Y[i:i+80],dtype=np.int32);assert (H.sum(2)==W[i:i+80,None]).all()and (H<=2*V[i:i+80,None,:]).all()
base=set(original['ids']);omitted=set(manifest['omitted']);allids=set(range(n))-omitted
assert len(base)==1265 and base<=allids and len(allids)==12131
fresh=sorted(allids-base);extra={int(i)for t in laws for i in t['special']}&base
for t in laws:
 assert int(t['mass'])>0
 for key,z in t['special'].items():
  i=int(key);assert len(z)==16 and all(type(x)==int and 0<=x<=2*v for x,v in zip(z,V[i]))and sum(z)==W[i]
def source(i,t):return np.array(t['special'].get(str(i),Y[i,t['origin']]),dtype=np.int64)
ordinary=sorted(base-extra);global_normal=sorted(allids-extra);mx=int(max(W))
# Every floating-point operand below represents a nonnegative integer, as does each
# partial dot-product sum. The maximum total is below 2^53, so binary64 FMA and
# ordinary binary64 addition/multiplication give exactly the integer dot product.
assert 29*u*mx*mx<2**53
allnormal=Y[global_normal].astype(np.float64);price=(allnormal@G*prob[:,None]).reshape(len(global_normal),-1).T.copy();del allnormal
new_index=sorted(fresh);newdiag={};count=0
for k in range(0,len(new_index),32):
 ids=new_index[k:k+32];H=Y[ids].astype(np.float64);scores=4*u*W[ids,None]*W[global_normal]-25*(H.reshape(len(ids),-1)@price)
 assert np.all(scores>=0)
 diags=4*u*W[ids]**2-25*((H@G*H).sum(2)@prob)
 for i,r in zip(ids,diags):
  assert float(r).is_integer();newdiag[i]=int(r)
 count+=scores.size
special=sorted(extra);prices=[]
for s in special:
 F=np.zeros((7,16),dtype=object)
 for t in laws:F[t['origin']]+=int(t['mass'])*(source(s,t)@G).astype(object)
 prices.append(F.reshape(-1).tolist())
Q=np.asarray(prices,dtype=object).T
for k in range(0,len(fresh),64):
 ids=fresh[k:k+64];H=Y[ids].astype(np.int64).reshape(len(ids),-1)
 s=4*D*W[ids,None].astype(object)*W[special]-25*(H.astype(object)@Q);assert np.all(s>=0)
count+=len(fresh)*len(special);assert count==len(fresh)*(len(base)+len(fresh))
def actual(i,t):return source(i,t)if i in base else Y[i,t['origin']].astype(np.int64)
def detail(i,j):
 return 4*D*int(W[i])*int(W[j])-25*sum(int(t['mass'])*int((actual(i,t)@G)@actual(j,t))for t in laws)
base_zero=sorted(i for i in base if detail(i,i)==0)
allzero=sorted(set(base_zero)|{i for i,x in newdiag.items()if not x})
assert len(base_zero)==13 and len(allzero)==15
adj={i:{j for j in allzero if i!=j and detail(i,j)==0}for i in allzero};cliques=[]
def bron(r,P,X):
 if not P and not X:cliques.append(tuple(sorted(r)));return
 u=max(P|X,key=lambda i:len(P&adj[i]))
 for i in tuple(P-adj[u]):
  bron(r|{i},P&adj[i],X&adj[i]);P.remove(i);X.add(i)
bron(set(),set(allzero),set())
def balanced(ids):
 mask=sum(1<<j for j in range(16)if V[list(ids),j].any());part={}
 for j in range(16):
  if mask>>j&1:part.setdefault(g[j]&mask,[]).append(j)
 cs=list(part.values())
 return len(cs)==5 and all(sum(g[c[0]]>>b[0]&1 for b in cs)==2 for c in cs)and all(5*sum(V[i,j]for j in c)==W[i]for i in ids for c in cs)
sp=manifest['strict_segment'];i,j=sp['ids'];assert {z for z in cliques if not balanced(z)}=={(i,j)}
h=np.array(sp['halves'],dtype=np.int64);assert (h>=0).all()and (h<=2*V[[i,j]]).all()and np.array_equal(h.sum(1),W[[i,j]])
r=4*W[[i,j],None]*W[[i,j]]-25*h@G@h.T;assert r.tolist()==sp['residual'] and np.min(r)>0
truepieces=sorted(z for z in cliques if balanced(z));assert len(truepieces)==5
# Coordinate reflection preserves the original graph and every actual price inequality.
sigma=[5,4,3,2,1,0,7,6,12,11,10,9,8,13,14,15];forms={tuple(r)for r in original['rows']};assert {tuple(r[v]for v in sigma)for r in forms}==forms
assert np.array_equal(G[np.ix_(sigma,sigma)],G);lab={tuple(r):j for j,r in enumerate(V)};ref=[lab[tuple(a[sigma])]for a in V]
mirror={ref[i]for i in allids};assert ref[541]==612 and ref[11476]==11476
diag_positive=[Fraction(v,u*int(W[i])**2)for i,v in newdiag.items()if v>0]
zero_positive=[Fraction(detail(i,j),D*int(W[i])*int(W[j]))for i in allzero for j in allzero if i>j and detail(i,j)>0]
print(json.dumps(dict(original_rays=n,certified_rank=16,original_predecessor=len(base),extended=len(fresh),certified=len(allids),new_new=len(fresh)*(len(fresh)+1)//2,new_old=len(fresh)*len(base),original_positive_hulls=truepieces,extra_zero_pair=[i,j],segment_slack=sp['residual'],minimum_new_positive_normalized_diagonal=str(min(diag_positive)),sixteen_highest_reciprocal_sum=str(sum(1/x for x in sorted(diag_positive)[:16])),least_positive_sharp_cross=str(min(zero_positive)),old_reflected_union=len(allids|mirror),old_reflected_intersection=len(allids&mirror),catalog_sha256=hashlib.sha256((p/'rows.u16').read_bytes()).hexdigest()),indent=2))
