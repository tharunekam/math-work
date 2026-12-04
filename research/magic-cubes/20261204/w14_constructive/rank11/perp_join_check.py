from fractions import Fraction as F
from pathlib import Path
from perp_point_verify import add,mul
import sys
def main(pts,checks):
 rows=[tuple(F(int(t[2*i]),int(t[2*i+1])) for i in range(2)) for t in (s.split() for s in Path(pts).read_text().splitlines()[1:])];ct=0
 for s in Path(checks).read_text().splitlines():
  p,i,j,*vs=map(int,s.split());a,b=rows[i];c,d=rows[j];g=c**3-a**3
  def curve(u,v):q=u*u+u*v+v*v;return 12*q,36*(u+v)*q
  A,B=curve(c,a),curve(d,b)
  for z,(m,n) in enumerate([(2,0),(0,2),(1,1),(1,-1)]):
   P=add(mul(A,m),mul(B,n))
   for k in range(2):
    if P is None:val=p
    else:
     x,y=P;t=(((-1)**k*y-36*g)/(6*x))**3-a**3
     val=t.numerator*pow(t.denominator,-1,p)%p if t.denominator%p else p
    assert val==vs[2*z+k],(p,i,j,z,k,val,vs)
    ct+=1
 print('exact rational group and projective modular residues agree for',ct,'signed transverse shifts')
if __name__=='__main__':main(*sys.argv[1:])
