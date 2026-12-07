"""Verify each physical half-mass lottery and compute a large strictly covered 47/120 convex hull."""
import base64
from hashlib import sha256
from fractions import Fraction
import json
import lzma
from pathlib import Path
import subprocess
import sys
import tempfile
import zlib
import numpy as np
from verify_lower_independence_slabs import clipped_generators
from verify_deficient_cover import read,PINS

ROOT=Path(__file__).resolve().parent
def run(filename):
 raw=filename.read_bytes()
 if filename.suffix=='.b64':raw=lzma.decompress(base64.b64decode(raw.strip(),validate=True))
 p=json.loads(raw);old=next(r for r in json.loads((ROOT/'signed-price-squares.json').read_bytes())if r['flag']==p['flag'])
 origin=read('sharp-joins-2.json',PINS[2]);assert p['flag']==2 and p['cap']=='47/120' and old['cap']==p['source_cap']
 v,nn=clipped_generators(origin,47,120);s=np.array(v,np.int64);V=s;mass=s.sum(axis=1);n=len(v);assert n==p['rays']
 A=np.array([[m>>j&1 for j in range(12)]for m in nn],np.int64)
 arr=lambda txt,dt: np.frombuffer(zlib.decompress(base64.b64decode(txt,validate=True)),dtype=dt)
 ids=arr(p['old_indices_uint16le'],'<u2')
 assert len(ids)==n;generator_bytes=json.dumps(v,separators=(',',':')).encode()
 mom=[];diag=np.zeros(n,dtype=np.int64);den=np.ones(n,dtype=np.int64)
 extra={(i,k):code for i,k,code in p['custom_half_codes']};assert len(extra)==len(p['custom_half_codes'])
 mixed={x['i']:x for x in p['fractional_half_codes']};assert len(mixed)==len(p['fractional_half_codes'])
 for i,rec in mixed.items():assert 0<=i<n and rec['den']>0;den[i]=rec['den']
 def half(i,code):
  m,j=divmod(code,13);assert 0<=m<4096 and (m>>j)&1==0
  h=2*s[i]*((m>>np.arange(12))&1)
  if j<12:h[j]=mass[i]-h.sum()
  assert min(h)>=0 and np.all(h<=2*s[i]) and h.sum()==mass[i];return h
 def fill(o):
  assert sorted(o)==list(range(12));c=2*s[:,o]
  return np.maximum(0,np.minimum(c,mass[:,None]-(c.cumsum(axis=1)-c)))[:,np.argsort(o)]
 lotto=old['lottery'];T=sum(w for w,*_ in lotto);z=[]
 assert T*int(mass.max())**2*int(den.max())<2**63
 assert len(lotto)==len(p['old_price_choices_bits'])
 for k,((w,o,b,_),txt)in enumerate(zip(lotto,p['old_price_choices_bits'])):
  assert type(w)is int and w>0
  bs=np.unpackbits(arr(txt,'u1'),bitorder='little');assert len(bs)==8*((n+7)//8) and not bs[n:].any()
  y=np.where(bs[:n,None],fill(b),fill(o))
  for (i,j),c in extra.items():
   if k==j:y[i]=half(i,c)
  assert np.array_equal(y.sum(axis=1),mass) and (y>=0).all() and (y<=2*s).all()
  q=(y*(y@A)).sum(axis=1);y=y*den[:,None];q=q*den
  for i,rec in mixed.items():
   assert len(rec['rows'])==len(lotto);terms=rec['rows'][k]
   assert len({j for j,t in terms})==len(terms) and sum(t for j,t in terms)==den[i]
   y[i]=0;q[i]=0
   for code,t in terms:
    assert type(t)is int and t>0;h=half(i,code);y[i]+=t*h;q[i]+=t*int(h@A@h)
  assert np.array_equal(y.sum(axis=1),mass*den)
  mom.append(y);z.append(w*(y@A));diag+=w*q
 fields=np.column_stack([arr(txt,'i1')[ids].astype(np.int64)*1000 for w,txt in old['signed_squares']])
 fw=np.array([w for w,txt in old['signed_squares']]);assert min(fw)>0
 assert len({i for i,a in p['field_overrides']})==len(p['field_overrides'])
 for i,a in p['field_overrides']:assert 0<=i<n and len(a)==len(fw);fields[i]=a
 assert sum(int(t)*int(np.max(abs(fields[:,j])))**2 for j,t in enumerate(fw))<2**63
 assert 25*T*int(np.max(mass*den))**2<2**125 and sys.byteorder=='little'
 with tempfile.TemporaryDirectory()as tt:
  d=Path(tt);exe=d/'audit';out=d/'numeric.bin'
  with out.open('wb')as f:
   for x in ([n,12*len(lotto),len(fw),T,old['square_denominator']],mass,den,diag,np.column_stack(mom),np.column_stack(z),fields,fields*fw):np.asarray(x,dtype='<i8',order='C').tofile(f)
  subprocess.run(['c++','-O3','-std=c++17',str(ROOT/'physical_partial_cap.cpp'),'-o',str(exe)],check=True)
  rows=subprocess.check_output([str(exe),str(out)]).splitlines()
 pairs={tuple(map(int,line.split()))for line in rows};assert len(pairs)==len(rows)
 # Remove the fewest high-degree offenders greedily, also removing negative diagonals.
 drop={i for i,j in pairs if i==j};bad=[set() for i in range(n)]
 for i,j in pairs:
  if i!=j and i not in drop and j not in drop:bad[i].add(j);bad[j].add(i)
 while any(bad):
  i=max(range(n),key=lambda j:(len(bad[j]),-j));drop.add(i)
  for j in bad[i]:bad[j].remove(i)
  bad[i]=set()
 for i in sorted(drop,reverse=True):
  if (i,i)not in pairs and not any((max(i,j),min(i,j))in pairs for j in range(n)if j not in drop):drop.remove(i)
 assert all(i in drop or j in drop for i,j in pairs)
 # Exact full-dimensionality and a relative open part of the new cutoff.
 owner=668
 pos=[i for i in range(n)if i not in drop]
 price=lambda i:Fraction(sum(v[i][j] for j in range(12) if owner>>j&1),int(mass[i]))
 tight={i for i in pos if price(i)==Fraction(47,120)}
 basis=[0,1,2,3,4,9,16,30,47,48,154,845]
 basis_cut=[9,10,12,14,16,18,38,57,58,162,849]
 assert all(i in pos for i in basis)and set(basis_cut)<=tight
 def rank(rows):
  a=[[Fraction(y)for y in v[i]]for i in rows];x=0
  for j in range(12):
   pivot=next((k for k in range(x,len(a))if a[k][j]),None)
   if pivot is None:continue
   a[x],a[pivot]=a[pivot],a[x];q=a[x][j];a[x]=[u/q for u in a[x]]
   for k in range(x+1,len(a)):
    t=a[k][j];a[k]=[u-t*w for u,w in zip(a[k],a[x])]
   x+=1
   if x==len(a):break
  return x
 assert rank(basis)==12 and rank(basis_cut)==11
 assert sum(price(i)>Fraction(43,110)for i in pos)==len(tight)==2659
 b=[8,7,4,8,3,8,7,4,4,4,4,4]
 assert b in origin['extremeRays']and sum(b)==65 and sum(b[j]for j in range(12)if owner>>j&1)==23
 distance=max(sum(abs(Fraction(x,65)-Fraction(y,sum(r)))for x,y in zip(b,r))/2 for r in origin['extremeRays'])
 assert distance==Fraction(46,65)
 t=Fraction(13,184000000);astar=(Fraction(43,110)-t*Fraction(23,65))/(1-t)
 assert Fraction(43,110)<astar<Fraction(11,28) and Fraction(2,5)*distance*t==Fraction(1,50000000)
 return dict(physical_source=PINS[2],lottery_sha=sha256(raw).hexdigest(),generator_sha=sha256(generator_bytes).hexdigest(),
  cap='47/120',physical_generators=n,conditionally_randomized=len(mixed),lottery_policies=len(lotto),
  polar_tests=n*(n+1)//2,nonpositive_adjusted_pairs=len(pairs),nonpositive_diagonals=sum(i==j for i,j in pairs),
  physical_generators_in_strict_hull=n-len(drop),at_larger_cutoff=len(tight),normalized_dimension=11,new_cap_face_dimension=10,defining_omitted_indices=sorted(drop),
  unordered_energy_upper='999999/50000000',complete_extended_independence_cap=str(astar),omitted_below_alpha_cutoff={str(price(i)):i for i in drop if price(i)<Fraction(47,120)})
if __name__=='__main__':print(json.dumps(run((Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'physical-47-120-generators.json.xz.b64')),indent=2))
