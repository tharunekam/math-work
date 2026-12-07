"""Reconstruct all signed price domains and verify integer contradictions without an LP package."""
from collections import Counter
from fractions import Fraction
import argparse
import base64
import lzma
from hashlib import sha256
import json
from math import lcm
from pathlib import Path
from explore_full_critical import BASE,ORIGINAL,bits,read,independent_set,maximal,cells,constraints
from verify_vega13_union_counts import iso

def positive_domains(G,original):
 doc=json.loads(Path(original).read_bytes())
 raw=(BASE/'original-circular-domains.json').read_bytes()
 assert sha256(raw).hexdigest()=='1da9ef0f0159a377fffd752abf32b03e32c6a8cf5b947cc41783b167b2380d02'
 actual=[]
 for rows,assignments in [(doc['host_Vega13_rows'],doc['maps_to_Vega13'])]+[
  ([sum(1<<j for j in range(3*d-1) if d<=(j-i)%(3*d-1)<2*d) for i in range(3*d-1)],maps)
  for d,maps in [(3,json.loads(raw)['maximal_additional_A3_maps']),(4,doc['maps_to_Andrasfai_F4'])]]:
  for m,phi in assignments.items():
   m=int(m);assert len(phi)==16 and set(bits(m))=={j for j,x in enumerate(phi)if x>=0}
   assert all(0<=phi[i]<len(rows) for i in bits(m))
   assert all((rows[phi[i]]>>phi[j])&1 for i in bits(m)for j in bits(G[i]&m))
   actual.append(m)
 ds=actual
 residual=[m for m in range(65536) if not any(m&d==m for d in ds)]
 assert len(residual)==116
 models=[];orbits=[];trans={}
 for m in residual:
  s=list(bits(m));graph=[{j for j,y in enumerate(s) if G[x]>>y&1}for x in s]
  for k,(r,g)in enumerate(models):
   perm=iso(graph,g)
   if perm is not None:break
  else:
   k=len(models);models.append((m,graph));orbits.append([]);perm=dict(enumerate(range(len(s))))
  assert all((j in graph[i])==(perm[j]in models[k][1][perm[i]])for i in range(len(s)) for j in range(len(s)))
  orbits[k].append(m)
 return {r:o for (r,g),o in zip(models,orbits)}

def descriptor(L,S):return [[r-10*k*int(bool(m&1<<j))for j in bits(S)] for m,k,r,_ in L]
def dual(L,S):
 import numpy as np
 from scipy.optimize import linprog
 mat=descriptor(L,S);m=np.asarray([*zip(*mat),[int(q[3])for q in L]])
 res=linprog(np.ones(len(L)),A_eq=m,b_eq=[0]*(len(m)-1)+[1],bounds=(0,None),method='highs')
 if not res.success:return None
 fr=[Fraction(float(x)).limit_denominator(10**6)for x in res.x];den=lcm(*(v.denominator for v in fr))
 return [[j,v.numerator*(den//v.denominator)]for j,v in enumerate(fr)if v]
def verify_dual(y,L,S):
 assert y and all(type(j)is int and type(w)is int and w>0 and 0<=j<len(L)for j,w in y)
 assert len(set(j for j,w in y))==len(y)
 assert sum(w for j,w in y if L[j][3])>0
 # A nonnegative combination of all rows is identically zero but strictly positive on a witness.
 for v in bits(S):assert sum(w*(L[j][2]-10*L[j][1]*((L[j][0]>>v)&1))for j,w in y)==0
def audit(original,certpath,generate,limit=None):
 g=read(original);orbits=positive_domains(g,original)
 print('isotypes',list(orbits),flush=True,file=__import__('sys').stderr)
 keys=sorted(orbits,key=lambda m:(m!=65535,-m.bit_count(),m))
 if limit:keys=keys[:limit]
 if certpath.exists():
  raw=certpath.read_bytes()
 elif not generate:
  raw=lzma.decompress(base64.b64decode(Path(str(certpath)+'.xz.b64').read_text().strip(),validate=True))
 else:raw=b'{}'
 packet=json.loads(raw)
 summary={};weightmax=0;terms=0;root_count=0;star_count=0;open_problems=[]
 for s in keys:
  ind=independent_set(g,s);owners=maximal(ind);results={};so=packet.get(str(s),{})
  for I in owners:
   zs=so.get(str(I),{});expected=set();nr=0;ng=0;no=0
   for sign,p,lo,ti in cells(g,s,I):
    k=''.join(str(v+1)for v in sign);expected.add(k)
    L=constraints(g,s,I,ind,owners,p,sign,lo,ti)
    if k not in zs:
     assert generate,(s,I,k)
     d=dual(L,s)
     if d is None:
      d={str(x):dual(L+[(g[x]&ti,-1,-1,False)],s) for x in bits(I)if g[x]&ti}
     zs[k]=d
    d=zs[k];nr+=1
    if isinstance(d,list):obligations=[(d,L)]
    else:
     assert set(map(int,d))=={x for x in bits(I)if g[x]&ti}
     obligations=[(v,L+[(g[int(x)]&ti,-1,-1,False)])for x,v in d.items()];ng+=1
    for v,rows in obligations:
     if v is None:
      open_problems.append([s,I,k,rows[-1][0]]);no+=1;continue
     verify_dual(v,rows,s);terms+=len(v);weightmax=max(weightmax,max(t for _,t in v))
    root_count+=1;star_count+=0 if isinstance(d,list)else len(d)
   assert set(zs)==expected
   so[str(I)]=zs;results[str(I)]=[nr,ng,no]
  assert set(so)==set(map(str,owners));packet[str(s)]=so
  summary[str(s)]={'class':orbits[s],'owners':results}
  print(s,len(owners),sum(r[0]for r in results.values()),sum(r[2] for r in results.values()),flush=True,file=__import__('sys').stderr)
  if generate:
   tmp=certpath.with_suffix('.tmp');tmp.write_text(json.dumps(packet,separators=(',',':'))+'\n');tmp.replace(certpath)
 if not limit:assert set(packet)==set(map(str,orbits))
 if generate:raw=certpath.read_bytes()
 return dict(original_sha256=ORIGINAL,integer_certificate_sha256=sha256(raw).hexdigest(),verified_models=len(keys),registered_residual=len(orbits),
    physical_supports=sum(map(len,orbits.values())),covered_by_original_hosts=65536-sum(map(len,orbits.values())),
    positive_multiplier_terms=terms,largest_integer_coefficient=weightmax,signed_owner_cells=root_count,tied_witness_subcells=star_count,open= open_problems,domains=summary)
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--original',default=BASE.parent/'vega16-support-certificates.json')
 p.add_argument('--generate',action='store_true');p.add_argument('--limit',type=int);p.add_argument('--cert',type=Path,default=BASE/'all-original-critical-duals.json')
 a=p.parse_args();print(json.dumps(audit(a.original,a.cert,a.generate,a.limit),indent=2))
