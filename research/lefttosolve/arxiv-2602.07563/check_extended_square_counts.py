"""Outward interval Schur inertia, with exact numerator from (41).
Every accepted separation is strict; ambiguous intervals trigger higher precision.
"""
from check_square_origin_counts import poly,primitive
from pathlib import Path
from fractions import Fraction
from math import comb
import json,hashlib,sys
def shifted(p,a,b):
 n=len(p)-1;B=b.numerator;D=b.denominator
 c=p if a==0 else [sum(comb(j,i)*p[j] for j in range(i,n+1)) for i in range(n+1)]
 return [x*B**i*D**(n-i) for i,x in enumerate(c)]
def upper(p):return max(abs(p[0]),abs(p[1]))
def lower(p):return 0 if p[0]<=0<=p[1] else min(abs(p[0]),abs(p[1]))
def certify(p,bits):
 Q=1<<bits
 def ceil(a,b):return -((-a)//b)
 def renorm(l,h,s):return l*Q//s,ceil(h*Q,s)
 s=max(map(abs,p));v=[renorm(x,x,s) for x in p];seq=[]
 while len(v)>1:
  A=v[0];B=v[-1]
  if lower(A)>upper(B):den=A;num=B;keep=slice(None,-1);seq.append('-')
  elif lower(B)>upper(A):den=B;num=A;keep=slice(1,None);seq.append('+')
  else:return None
  cc=[(n*Q,d) for n in num for d in den];lo=min(a//b for a,b in cc);hi=max(ceil(a,b) for a,b in cc)
  w=[]
  for x,y in zip(v,v[::-1]):
   corners=[lo*y[0],lo*y[1],hi*y[0],hi*y[1]]
   w.append((x[0]-ceil(max(corners),Q),x[1]-min(corners)//Q))
  v=w[keep];s=max(map(upper,v))
  if s==0:return None
  v=[renorm(l,h,s) for l,h in v]
 if lower(v[0])==0:return None
 return ''.join(seq)
def run(first,last):
 rows=[]
 for k in range(first,last+1):
  p=primitive(poly(k));N=len(p)-1;gap=Fraction(1,k*(k-2))
  row={'k':k,'degree':N,'primitive_numerator_sha256':hashlib.sha256((' '.join(map(str,p))).encode()).hexdigest()}
  for nm,a,b in [('origin_unit',0,Fraction(1)),('origin_second_pole',0,1+gap),('center_first_pole',1,gap)]:
   v=shifted(p,a,b)
   bits=max(256,4*N)
   while True:
    seq=certify(v,bits)
    if seq is not None:break
    bits*=2
    assert bits<32768
   row[nm]={'inner':seq.count('+'),'boundary':0,'precision_bits':bits,'strict_reductions':seq}
  assert row['origin_unit']['inner']==0 and row['center_first_pole']['inner']==1
  rows.append(row);print(k,N,[(nm,row[nm]['inner'],row[nm]['precision_bits']) for nm in ('origin_unit','origin_second_pole','center_first_pole')],flush=True)
 return rows
if __name__=='__main__':
 first,last=map(int,sys.argv[1:3]);res=run(first,last)
 dest=Path(__file__).with_name('SQUARE_EXTENDED_COUNTS_'+str(first)+'_'+str(last)+'.json');dest.write_text(json.dumps(res,indent=2)+'\n')
