"""Search new independent pooled directions, including signed offsets by each other visible point."""
from near_axis import *
from product import all_points
import numpy as np
def run(d,g,full_box=None):
 G=[tuple(map(F,P)) for P in g['points']];bis=g['basis_indices'];base=[G[i] for i in bis]
 offs=[None]+[(i,z) for i in range(len(G)) if i not in bis for z in (-1,1)]
 r=len(bis);B={2:42,3:12,4:5,5:3,6:2}[r] if full_box is None else full_box; width=2*B+1
 if full_box is not None:offs=[None]
 ar=[]
 for i,t,K,sc,old in g['seeds']:
  if full_box is None and old>=r:continue
  M,A=prepare(lines[i])
  if t:M,A=list(zip(*M)),list(zip(*A))
  h,j=next((i,j) for i in range(3) for j in range(3) if not M[i][j]);l,u=sorted([i for i in range(3) if i!=h],key=lambda i:A[i][0])
  delta=F(A[h][0]-A[l][0],sc**3);mask=np.ones((len(offs),width**r),bool)
  ar.append((i,t,M,h,j,l,u,sc,delta,mask))
 if not ar:return None
 used=[];ctrl=0
 for p0 in primerange(7,800):
  p=int(p0)
  if p%3!=1 or d%p==0 or any(rec[7]%p==0 for rec in ar):continue
  GG=[reduce_pt(P,p) for P in G];grp=sorted(all_points(GG,p),key=lambda P:(-1,-1) if P is None else P);ix={P:i for i,P in enumerate(grp)}
  trans={}
  def tr(P):
   if P not in trans:trans[P]=np.array([ix[add(z,P,p)] for z in grp],dtype=np.int16)
   return trans[P]
  def move(st,g,b):
   ups=[st];dns=[]
   fwd,rev=tr(g),tr(neg(g,p));t=st
   for n in range(b):ups.append(fwd[ups[-1]]);t=rev[t];dns.append(t)
   return np.stack(dns[::-1]+ups,axis=1).ravel()
  raw=np.array([ix[None]],dtype=np.int16)
  for b in bis:raw=move(raw,GG[b],B)
  lo=[None if P is None or not P[0] else (P[1]-36*d)*pow(6*P[0],-1,p)%p for P in grp]
  cubes={z**3%p for z in range(p)};offtr=[np.arange(len(grp),dtype=np.int16) if o is None else tr(GG[o[0]] if o[1]==1 else neg(GG[o[0]],p)) for o in offs]
  for i,t,M,h,j,l,u,sc,delta,mask in ar:
   dd=delta.numerator*pow(delta.denominator,-1,p)%p
   allowed=np.asarray([w is None or (w**3+dd)%p in cubes for w in lo])
   for k in range(3):
    if k!=j:
     orig=F(M[l][k],sc);val=orig.numerator*pow(orig.denominator,-1,p)%p
     assert (val**3+dd)%p in cubes;ctrl+=1
   for oi,perm in enumerate(offtr):mask[oi]&=allowed[perm][raw]
  used.append(p)
  if len(used)==35:break
 assert len(used)==35
 results=[]
 for i,t,M,h,j,l,u,sc,delta,mask in ar:
  cats=Counter();wins=[];seen=set()
  for oi,num in zip(*np.nonzero(mask)):
   idx=int(num);v=[]
   for z in range(r):v.append(idx%width-B);idx//=width
   v.reverse();P=exact_at(base,v);o=offs[int(oi)]
   if o is not None:P=add(P,G[o[0]] if o[1]==1 else neg(G[o[0]],None))
   if P in seen:cats['repeat_candidate']+=1;continue
   seen.add(P)
   if P is None or P[0]==0:cats['pole']+=1;continue
   x,y=P;low=(y-36*d)/(6*x);high=(y+36*d)/(6*x);assert high**3-low**3==d
   if min(low,high)<=0:cats['nonpositive']+=1;continue
   w=cube_root(low**3+delta)
   if w is None:cats['no_forced_cube']+=1;continue
   out=[list(q) for q in M];out[l][j]=sc*low;out[u][j]=sc*high;out[h][j]=sc*w
   if len({z for q in out for z in q})<9:cats['repetition']+=1;continue
   data={'kind':'additive_roots','roots':[[str(z) for z in q] for q in out]};wins.append(verify(data));cats['full']+=1;print('FULL',data,flush=True)
  results.append(dict(seed=i,transpose=t,exact=dict(cats),survivors=int(mask.sum()),wins=wins))
 return dict(d=d,rank=r,B=B,offsets=offs,vectors_per_axis=len(offs)*width**r,primes=used,controls=ctrl,results=results)
lines=[l for l in (here/'sum_atlas60000.log').read_text().splitlines() if l.startswith('eight ')]
if __name__=='__main__':
 groups=json.loads((here/'near_pool_bases.json').read_text())['groups'];done=[]
 for d,g in groups.items():
  e=run(int(d),g)
  if e:done.append(e)
 out=dict(domains=done,total=sum(e['vectors_per_axis']*len(e['results']) for e in done),wins=sum(len(s['wins']) for e in done for s in e['results']))
 (here/'near_pool_join.json').write_text(json.dumps(out,separators=(',',':'))+'\n');print(out['total'],out['wins'],len(done))
