"""Identify which previously archived bare pairs follow from two ordinary third-point completions in one plane."""
import argparse,base64,hashlib,json,struct,zlib
from pathlib import Path
import numpy as np
N=2187
def doc(p):return json.loads(p.read_bytes())
def un(s):return zlib.decompress(base64.b64decode(s))
def sha(b):return hashlib.sha256(b).hexdigest()
def leb(buf):
 k=n=0
 for v in buf:
  k|=(v%128)<<n
  if v<128:yield k;k=n=0
  else:n+=7
 assert n==0
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('bare',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
 spec=doc(a.bare/'manifest.json');flags=(a.bare/'bare.u8').read_bytes();assert sha(flags)==spec['bare_flags_sha256']
 F=np.frombuffer(flags,'uint8').reshape(3481,N)
 j=doc(a.bare/'bare-positive-sites.json');P={int(d):np.array([v for v,seed in row['new_positives']],dtype='int32') for d,row in json.loads(un(j['trace_json_zlib_base64'])).items()}
 small=np.fromfunction(lambda x,y:sum(place*((x//place+y//place)%3) for place in (1,3,9,27)),(81,81),dtype=np.int32)
 def plus(x,y):return small[x%81,y%81]+81*small[x//81,y//81]
 def affine(x,y):return plus(plus(x,y),plus(x,y))
 def axis(x,y):
  d=plus(x,plus(y,y));return np.minimum(d,plus(d,d))
 actual={};symmetric=set();duplicate=0;selector2=bytearray();selector3=bytearray();rows=[];counts=[0,0];H=hashlib.sha256();examples=[]
 for n,digest in spec['proof_shards']:
  f=a.bare/n;assert sha(f.read_bytes())==digest;raw=un(doc(f)['packed_zlib_base64']);it=iter(leb(raw))
  for k in it:
   short=k//N;ng=next(it);buf=np.fromiter(it,dtype=np.uint32,count=2*ng).reshape(ng,2);keys=np.cumsum(buf[:,0],dtype=np.uint32)
   gain=P[k];M,X=np.divmod(gain[buf[:,1]//27],N);Y=np.empty(ng,'int32')
   for m in np.unique(M):
    r=M==m;positive=np.sort(np.r_[np.flatnonzero(F[m]==1),gain[gain//N==m]%N]);Y[r]=positive[buf[r,1]%27]
   t=keys%N;Z=plus(t,affine(X,Y));sneg=plus(short,short)
   s0=plus(X,short);s1=plus(X,sneg);simple=(F[M,s0]==1)&(F[M,s1]==1)
   # If Y needs the same short hypothesis, two initial joins suffice for the pair before the exterior join.
   ya=plus(Y,short);yb=plus(Y,sneg);second=(F[M,ya]==1)&(F[M,yb]==1)
   two=simple&(F[M,Y]==1);three=simple&(F[M,Y]!=1)&second
   assert np.all(F[M,Z]==2) and np.all(affine(s0,s1)==X) and np.all(affine(ya,yb)==Y)
   assert np.array_equal(N*np.minimum(axis(X,Y),np.minimum(axis(X,Z),axis(Y,Z)))+t,keys)
   q=int(two.sum());r=int(three.sum());counts[0]+=q;counts[1]+=r
   selector2+=np.packbits(two,bitorder='little').tobytes();selector3+=np.packbits(three,bitorder='little').tobytes()
   ss=keys[(two|three)&(t==0)]
   for z in ss.tolist():
    pair=(min(k,z),max(k,z));duplicate+=pair in symmetric;symmetric.add(pair)
   rows.append([k,ng,q,r,len(ss)])
   if len(examples)<10:
    for i in np.flatnonzero(two)[:1]:
     examples.append(dict(hypotheses=[k,int(keys[i])],mark=int(M[i]),original_inside=list(map(int,(s0[i],s1[i],Y[i]))),forced=int(X[i]),original_outside=int(Z[i])))
   H.update(struct.pack('<II',k,ng));H.update(keys.astype('<u4').tobytes())
 assert H.hexdigest()==spec['canonical_signed_sha256']
 o=dict(scope='Bare specimen 323. Certificates require only displayed marked-plane inside/outside facts, the first proposed short, and the proposed signed companion. No plane equivalences, other signed values, or native host selections enter.',source_signed_sha256=H.hexdigest(),source_physical_flags_sha256=sha(flags),directed_two_join_proofs=counts[0],directed_three_join_proofs=counts[1],distinct_unordered_proved=sum(counts)-duplicate,distinct_short_short=len(symmetric),repeated_reversed_pairs=duplicate,rows=rows,description='Per-root ordinal selectors in the bare nine-shard packet, LSB first and padded to the next whole byte after every short root.',two_selector_sha256=sha(selector2),two_selector_zlib_base64=base64.b64encode(zlib.compress(selector2,9)).decode(),three_selector_sha256=sha(selector3),three_selector_zlib_base64=base64.b64encode(zlib.compress(selector3,9)).decode(),small_explicit_examples=examples)
 a.out.write_text(json.dumps(o,separators=(',',':'))+'\n');print(counts,o['distinct_unordered_proved'],len(symmetric),duplicate)
if __name__=='__main__':main()
