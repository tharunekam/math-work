"""Verify all rank-five through rank-seven images by physically projecting entire point lists."""
from importlib.machinery import SourceFileLoader
from pathlib import Path
from itertools import combinations,product
import json,numpy as np
p=SourceFileLoader('orig','check-seven-cores.py').load_module();V=p.V;P=p.powers
axes=np.array([z for z in range(1,2187) if z==p.ray[z]],dtype=int)
labels=np.arange(2187)
# Map to the physical six dimensional quotient using coordinates other than the first nonzero one.
Q=np.empty((len(axes),2187),dtype=np.int16)
for i,a in enumerate(axes):
 k=next(j for j in range(7) if V[a,j]);N=(V-(V[:,k]*V[a,k])[:,None]*V[a])%3
 Q[i]=p.ray[np.delete(N,k,axis=1)@P[:6]]
def clean_physical_images(C,blocks):
 c=list(map(int,C));pos=Q[:,c];ok=(np.diff(np.sort(pos,axis=1),axis=1)!=0).all(1)&(pos!=0).all(1)
 for i,j in combinations(range(len(c)),2):
  for s in p.sec(c[i],c[j]):
   ok&=(pos!=Q[:,s,None]).all(1)
 owned=[(set(c),False)];covered=set()
 for B in blocks:
  v=[c[i] for i in B];U=p.plane(v);u=Q[:,sorted(U)]
  ok&=(np.diff(np.sort(u,axis=1),axis=1)!=0).all(1)&(u!=0).all(1)
  owned.append((U-set(v),False));covered.update(combinations(sorted(B),2))
 for h in range(4):
  pts=set()
  for a in range(len(c)):
   if a!=h and tuple(sorted((h,a))) not in covered:pts.update(p.sec(c[h],c[a]))
  owned.append((pts,True))
 for i,(g,_) in enumerate(owned):
  ii=np.asarray(sorted(g));a=Q[:,ii];ok&=(a!=0).all(1)
  for h,_ in owned[:i]:
   for z in h:ok&=(a!=Q[:,z,None]).all(1)
 return ok
# Every projective line in F3^7, by two-dimensional RREF. Coordinates other
# than the two pivots are free after the respective row pivot.
def all_lines():
 out=[]
 for i,j in combinations(range(7),2):
  cols=[(r,c) for r,k in enumerate([i,j]) for c in range(k+1,7) if c!=j]
  D=np.zeros((3**len(cols),2,7),dtype=np.int16);D[:,0,i]=D[:,1,j]=1
  for n,(a,b) in enumerate(cols):D[:,a,b]=np.arange(len(D))//(3**n)%3
  u,v=D[:,0],D[:,1]
  out.append(p.ray[np.column_stack([u@P,v@P,((u+v)%3)@P,((u-v)%3)@P])])
 out=np.vstack(out);assert len(out)==99463
 return out
def triple_factors(C):
 S=V[C[:12]].T@V[C[:12]]%3
 # A rank-3 Gram with square discriminant has its unique summands among
 # the 13 projective rays of its column space.
 basis=[];span={0}
 for row in S:
  v=row@P
  if v in span:continue
  basis.append(row)
  if len(basis)>3:return []
  span={int(p.add(t,shift)) for t in span for shift in [0,v,p.op[v]]}
 if len(basis)!=3:return []
 T=np.array(sorted({int(p.ray[c]) for c in span}-{0}));U=V[T];sq=U[:,:,None]*U[:,None,:]
 L=triple_indices;good=np.all((sq[L[:,0]]+sq[L[:,1]]+sq[L[:,2]]-S)%3==0,axis=(1,2))
 return T[L[good]].tolist()
triple_indices=np.array(list(combinations(range(13),3)),dtype=np.int16)
def rank_batch(C):
 G=V[C[:,:12]];R=(np.transpose(G,(0,2,1))@G)%3
 # For each rank3 tensor at least one 3x3 principal minor is invertible.
 # Four-dimensional minors must vanish; this elimination instead computes exact rank.
 rk=np.zeros(len(R),dtype=int)
 for col in range(7):
  for k in range(col+1):
   ids=np.flatnonzero(rk==k)
   if not len(ids):continue
   choices=R[ids,k:,col]!=0;good=np.any(choices,axis=1);sel=ids[good];key=choices[good].argmax(1)+k
   if not len(sel):continue
   B=R[sel].copy();piv=B[np.arange(len(sel)),key].copy();B[np.arange(len(sel)),key]=B[:,k];B[:,k]=piv
   coef=B[:,k+1:,col]*B[:,k,col,None]
   B[:,k+1:]=(B[:,k+1:]-coef[:,:,None]*B[:,k,None,:])%3
   R[sel]=B
   # update after all groups so the same form is not advanced twice on one column
   if k==0: pass
   rk[sel]=-k-1
  rk=np.where(rk<0,-rk,rk)
 return rk
def main():
 models=json.load(open('three-negative-form-roster.json'));layouts=json.load(open('templates-282.json'))
 rec=np.loadtxt('seven-kernel-census.tsv',dtype=int);proof=[]
 pred=[r for r in models if r['core_dimension']==7];L=all_lines()
 for row,prior in zip(pred,rec):
  idx,mask=row['layout'],row['mask'];assert [idx,mask]==prior[:2].tolist()
  C=p.ray[np.array(row['coordinates']).T@P];B=layouts[idx]['blocks']
  ok=clean_physical_images(C,B);allowed=np.zeros(2187,dtype=bool);allowed[axes]=ok
  if 5 in row['physical']:assert not allowed[L].all(1).any()
  cand=Q[ok][:,C] if 6 in row['physical'] else np.empty((0,len(C)),dtype=int)
  ids=list(axes[ok]) if 6 in row['physical'] else []
  if 7 in row['physical']:cand=np.vstack([cand,C]);ids.append(0)
  dims=rank_batch(cand);stats={6:[sum(i!=0 for i in ids),0,0],7:[sum(i==0 for i in ids),0,0]}
  for j in np.flatnonzero(dims==3):
   U=cand[j].tolist();nn=triple_factors(U);h=6 if ids[j] else 7
   if not nn:continue
   assert len(nn)==1;stats[h][1]+=1
   N=nn[0]
   if set(U[:12])&set(N):continue
   W=U+[k for k in N if k not in U]
   if p.check(W,B) is None:continue
   stats[h][2]+=1;proof.append([idx,mask,h,int(ids[j]),0,*N,*W])
  assert stats[6]==prior[6:9].tolist() and stats[7]==prior[9:12].tolist(),(row['layout'],mask,stats,prior)
 ref=[[int(s) for s in t.split()] for t in Path('seven-kernel-positives.tsv').read_text().splitlines()]
 assert sorted(proof)==sorted(ref)
 print('Verified',len(pred),'signed kernels and',len(proof),'positive models by full coordinate-list projection, RREF line enumeration, and independent factor enumeration.')
if __name__=='__main__':main()
