"""An apex joined to its entire lower price polytope using a single additional square."""
import base64,hashlib,json,sys,zlib
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from verify_lower_independence_slabs import clipped_generators
from verify_deficient_cover import PINS,read
HERE=Path(__file__).resolve().parent

def audit(packet):
 u=packet['flag'];h=packet['apex'];ls=packet['terms'];margin=F(packet['normalized_slack'])
 assert 0<margin<1
 p=read(f'sharp-joins-{u}.json',PINS[u]);old=next(t for t in read('signed-price-squares.json')if t['flag']==u)
 cert=next(t for t in read('signed-price-squares-replay.json')if t['flag']==u)
 assert 1-50*F(cert['certified_upper_unordered'])>margin
 c=F(old['cap']);v=np.array(p['extremeRays'][h],np.int64);s=int(v.sum());owner=p['owner']
 assert c<F(sum(int(x) for j,x in enumerate(v)if owner>>j&1),s)<=F(2,5)
 verts,nb=clipped_generators(p,c.numerator,c.denominator)
 assert hashlib.sha256(json.dumps(verts,separators=(',',':')).encode()).hexdigest()==cert['generator_sha256']
 A=np.array([[m>>j&1 for j in range(12)]for m in nb],np.int64);V=np.array(verts,np.int64);S=V.sum(axis=1);M=int(S.max())
 def fill(order):
  assert sorted(order)==list(range(12));y=2*V[:,order]
  return np.minimum(y,np.maximum(0,S[:,None]-y.cumsum(axis=1)+y))[:,np.argsort(order)]
 Y=[];D=[];T=sum(w for w,*_ in old['lottery']);R=sum(w for w,_ in ls)
 assert all(type(n) is int and n>0 and len(codes)==len(old['lottery']) for n,codes in ls)
 assert T*R*s*M<2**63 and T*M*M<2**63 and 2500*M*M<2**63
 cross=np.zeros(len(S),np.int64);self=0
 for k,(w,a,b,t)in enumerate(old['lottery']):
  y,z=fill(a),fill(b);d=(y*(y@A)).sum(axis=1)-(z*(z@A)).sum(axis=1)
  y=np.where((2500*d>4*t*S*S)[:,None],z,y)
  assert np.all((y>=0)&(y<=2*V)) and np.array_equal(y.sum(axis=1),S)
  Y.append(y);D.append(w*(y@A));mu=np.zeros(12,np.int64)
  for n,codes in ls:
   code=codes[k];assert type(code)is int and 0<=code<13*4096
   m,j=divmod(code,13);assert not (m>>j)&1
   half=2*v*((m>>np.arange(12))&1)
   if j<12:half[j]=s-half.sum()
   assert sum(half)==s and np.all((half>=0)&(half<=2*v))
   self+=w*n*int(half@A@half);mu+=n*half
  cross+=w*(y@(A@mu))
 apex=1-F(25*self,4*T*R*s*s)-margin;assert apex>0
 pneg={}
 for i,(a,mass)in enumerate(zip(cross.tolist(),S.tolist())):
  g=1-F(25*a,4*T*R*s*mass)-margin
  if g<0:pneg[i]=-g
 idx=sorted(pneg);H=sum(y[idx]@d[idx].T for y,d in zip(Y,D));sf=[]
 for coef,data in old['signed_squares']:
  x=np.frombuffer(zlib.decompress(base64.b64decode(data,validate=True)),np.int8).astype(np.int64)
  assert len(x)==len(S);sf.append((coef,x[idx]))
 denom=old['square_denominator']*127**2
 corrected=sum(w*z[:,None]*z[None,:] for w,z in sf)
 worst=F(0);num=0
 for a,i in enumerate(idx):
  for b,j in enumerate(idx[:a+1]):
   lower=1-F(25*int(H[a,b]),4*T*int(S[i])*int(S[j]))-F(int(corrected[a,b]),denom)-margin
   ratio=pneg[i]*pneg[j]/(apex*lower)
   assert lower>0 and ratio<1
   worst=max(worst,ratio);num+=1
 return {'flag':u,'higher_apex':h,'full_lower_generators':len(V),'new_lower_apex_tests':len(V),
         'negative_lower_apex_pairs':len(idx),'exact_schur_comparisons':num,'worst_exact_ratio':str(worst),
         'upper_unordered':str((1-margin)/50)}

if __name__=='__main__':print(json.dumps([audit(p)for p in json.loads(Path(sys.argv[1]).read_bytes())],indent=2))
