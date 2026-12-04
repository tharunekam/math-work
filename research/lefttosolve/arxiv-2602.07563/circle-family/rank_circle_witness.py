"""Independent interpolation grid, circle orientation, and exact root count
at one off-square base point. No Schur routine from another file is used."""
from fractions import Fraction as F
from itertools import product
from math import comb,gcd,lcm
from pathlib import Path
import json,hashlib
from rank_circle_family import offset,degree as d,rank as k
def at(p,x):
 a=0
 for c in reversed(p):a=a*x+c
 return a
def value(m,n,u):
 z=F(m*n*u,k);L={(0,0):F(1)};D=1
 for i in range(1,k+1):
  h=n-k+i
  for j in range(i):
   a=(m-j)*h-(i-j)*z;v=h*L[i-1,j];D*=a
   if j:v+=(m-j)*(h*L[i-1,j-1]+(i-j+1)*z*L[i,j-1])
   L[i,j]=v/a
  L[i,i]=L[i-1,i-1]+z*L[i,i-1]/h
 return L[k,k]*D*F(k**d,(m*n)**k)
def concrete(v,rad,wanted):
 # Routh-Hurwitz on P(rad (s-1)/(s+1)), orienting the image toward the left.
 A=[]
 for j in range(d+1):
  A.append(sum(v[i]*rad**i*sum((-1)**(i-r)*comb(i,r)*comb(d-i,j-r)
        for r in range(max(0,j-d+i),min(j,i)+1)) for i in range(d+1)))
 A=A[::-1];rows=[A[0::2],A[1::2]];ww=len(rows[0])
 rows[1]+=[F(0)]*(ww-len(rows[1]))
 while len(rows)<=d:
  x,y=rows[-2:];assert y[0]!=0
  rows.append([(y[0]*a-x[0]*b)/y[0] for a,b in zip(x[1:],y[1:])]+[F(0)])
 qs=[x[0] for x in rows];assert all(qs) and sum((a>0)!=(b>0) for a,b in zip(qs,qs[1:]))==wanted
 def blob(v):
  return abs(v).to_bytes(max(1,(abs(v).bit_length()+7)//8),'big')
 return [{'sign':1 if q>0 else -1,'numerator_bits':abs(q.numerator).bit_length(),
    'denominator_bits':q.denominator.bit_length(),'absolute_numerator_sha256':hashlib.sha256(blob(q.numerator)).hexdigest(),
    'denominator_sha256':hashlib.sha256(blob(q.denominator)).hexdigest()} for q in qs]
def evalcoef(M,N):
 t=offset()
 return [sum(a[i]*M**q*N**r for (q,r),a in t.items()) for i in range(d+1)]
def main():
 for M,N in product(range(d+1),repeat=2):
  v=evalcoef(M,N)
  for u in range(-d,1):assert at(v,u)==value(k+M,k+N,u)
 certfile=Path(__file__).with_name(f'RANK{k}_SHARP_COEFFICIENTS.json')
 if not certfile.exists():certfile=Path(__file__).with_name(f'RANK{k}_SHARP_COEFFICIENTS_GMP.json')
 cert=json.loads(certfile.read_text())
 h=F(cert['initial_isolating_bracket'][1]);x=concrete(evalcoef(1,1),h,0)
 assert all(t['sign']==1 for t in x)
 y=concrete(evalcoef(0,0),h,1)
 # All polynomials in each dimension have degree <= 15; the grid is determining.
 out={'exact_determining_grid_identities':(d+1)**3,'off_square_board':[k+1,k+1],
 'test_radius':str(h),'Routh_first_column_strictly_positive':True,'Routh_rational_digests':x,'square_exactly_one_zero':True,'square_Routh_first_column':y}
 Path(__file__).with_name(f'RANK{k}_WITNESS.json').write_text(json.dumps(out,indent=2)+'\n')
 print('PASS',out['exact_determining_grid_identities'],'values and',len(x),'exact Routh entries')
if __name__=='__main__':main()
