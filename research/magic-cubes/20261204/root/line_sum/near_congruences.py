"""All-height coefficient-class obstruction on the nine fully certified Mordell-Weil bases."""
from near_axis import *
from product import all_points
from hashlib import sha256
import numpy as np
lines=[l for l in (here/'sum_atlas60000.log').read_text().splitlines() if l.startswith('eight ')]
groups=json.loads((here/'near_pool_bases.json').read_text())['groups'];out=[]
mods=[5,7,12]  # pairwise coprime
def mul(P,n,p):
 S=None
 while n:
  if n&1:S=add(S,P,p)
  P=add(P,P,p);n//=2
 return S
for ds,g in groups.items():
 d=int(ds);r=g['lower']
 if r!=g['upper'] or r<4:continue
 GG=[tuple(map(F,g['points'][i])) for i in g['basis_indices']]
 anchors=[]
 for i,t,K,sc,old in g['seeds']:
  M,A=prepare(lines[i])
  if t:M,A=list(zip(*M)),list(zip(*A))
  h,j=next((i,j) for i in range(3) for j in range(3) if not M[i][j])
  l,u=sorted([i for i in range(3) if i!=h],key=lambda i:A[i][0]);delta=F(A[h][0]-A[l][0],sc**3)
  anchors.append(dict(seed=i,t=t,delta=delta,mask={m:np.ones(m**r,dtype=bool) for m in mods},active={m:[] for m in mods}))
 for pp in primerange(7,750):
  p=int(pp)
  if p%3!=1 or d%p==0:continue
  G=[reduce_pt(P,p) for P in GG];grp=sorted(all_points(G,p),key=lambda P:(-1,-1) if P is None else P);ix={P:i for i,P in enumerate(grp)}
  cubes={w**3%p for w in range(p)}
  lc=[None if P is None or not P[0] else pow((P[1]-36*d)*pow(6*P[0],-1,p),3,p) for P in grp]
  for m in mods:
   if gcd(len(grp),m)==1:continue
   H=all_points([mul(P,m,p) for P in G],p)
   if len(H)>70:continue  # Omitting a prime can only weaken a necessary sieve.
   unseen=set(grp);qclass=np.full(len(grp),-1,dtype=np.int16);qid=0
   while unseen:
    P=min(unseen,key=lambda P:(-1,-1) if P is None else P);coset={add(P,Q,p) for Q in H}
    assert coset<=unseen;unseen-=coset;qclass[[ix[Q] for Q in coset]]=qid;qid+=1
   image=None
   for a in anchors:
    delta=a['delta']
    if delta.denominator%p==0:continue
    v=delta.numerator*pow(delta.denominator,-1,p)%p
    bits=np.asarray([x is None or (x+v)%p in cubes for x in lc])
    ok=np.zeros(qid,dtype=bool);ok[qclass[bits]]=True
    if ok.all():continue
    if image is None:
     raw=np.array([ix[None]],dtype=np.int16)
     for generator in G:
      tr=np.asarray([ix[add(P,generator,p)] for P in grp],dtype=np.int16);states=[raw]
      for j in range(1,m):states.append(tr[states[-1]])
      raw=np.stack(states,axis=1).ravel()
     image=qclass[raw]
     assert len(image)==m**r
    a['mask'][m]&=ok[image];a['active'][m].append([p,len(H),qid,int(ok.sum())])
 for a in anchors:
  rows={}
  for m in mods:
   mask=a['mask'][m];assert mask[0] and mask.any()
   rows[m]=dict(passing=int(mask.sum()),total=len(mask),mask_sha256=sha256(np.packbits(mask,bitorder='little').tobytes()).hexdigest(),primes=a['active'][m])
  density=F(1)
  for e in rows.values():density*=F(e['passing'],e['total'])
  out.append(dict(d=d,rank=r,seed=a['seed'],transpose=a['t'],delta=str(a['delta']),moduli=rows,allowed_density=str(density)))
 print('d',d,'rank',r,flush=True)
j=dict(scope='Necessary all-height coefficient congruences in exact full bases; no exclusion of all vectors (old columns and local poles remain).',order='Lexicographic tuple with last coordinate varying fastest, starting at zero',axes=out)
(here/'near_congruences.json').write_text(json.dumps(j,separators=(',',':'))+'\n')
print('axes',len(out),'min',min(F(e['allowed_density']) for e in out),'max',max(F(e['allowed_density']) for e in out))
