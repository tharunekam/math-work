"""Certify |A(x+i t)|^2 on the whole right half-plane simultaneously,
without a winding number, stable anchor, or interior root-continuity theorem."""
from rank6_coefficients import offset,degree as d
from check_rank6_sharp import binom_matrix
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
def main():
 doc=json.loads(Path(__file__).with_name('RANK6_SHARP_COEFFICIENTS.json').read_text());T=int(doc['global_l1_majorant'])
 l=F(doc['transport_left']);h=F(doc['transport_right']);Q=1<<doc['fixed_grid_bits'];E=(d+1)**3
 K=binom_matrix();A,D=l.numerator,l.denominator;pw=[A**k*D**(d-k) for k in range(d+1)];scale=D**d
 cc=[{key:(sum(row[k]*v[k]*pw[k] for k in range(d+1))*Q)//scale for key,v in offset().items()} for row in K]
 assert F(min(cc[-2].values()),Q)>d*T*(h-l)+F(1,Q)
 err=2*d*T*T*(h-l)+2*T*F(E,Q)+F(E,Q)**2
 total=sum(abs(v) for p in cc for v in p.values());width=2*d+1
 bits=(2*2**(2*d)*total**2+1).bit_length();mask=(1<<bits)-1;high=1<<(bits-1)
 packed=[sum(v<<(bits*(a+width*b)) for (a,b),v in q.items()) for q in cc]
 prod={(i,j):packed[i]*packed[j] for i in range(d+1) for j in range(i,d+1)}
 minima=[];bad=[]
 for n in range(2*d-1):
  for j in range(n//2+1):
   r=2*j;V=0
   for i in range(max(0,n-d),n//2+1):
    v=n-i
    k=sum((-1)**(j+b)*comb(i,r-b)*comb(v,b) for b in range(max(0,r-i),min(v,r)+1));V+=(1 if i==v else 2)*k*prod[i,v]
   least=None
   for _ in range(width**2):
    z=V&mask
    if z>=high:z-=mask+1
    V=(V-z)>>bits;least=z if least is None else min(least,z)
   assert V==0
   # For this total degree and t power the angular integer transform has norm <= binom(n,2j).
   delta=comb(n,r)*err
   if F(least,Q*Q)<=delta:bad.append((n,j))
   minima.append([n,j,str(least)])
  print(n,'negative/uncertified slots so far:',bad,flush=True)
 out={'rank':6,'uncertified_pairs':bad,'squared_modulus_coefficient_blocks':len(minima),'strict_scalar_coefficients_if_pass':len(minima)*width**2,
      'fixed_precision':Q.bit_length()-1,'packed_bits':bits,'error_unscaled':str(err),'minimums_in_units_of_inverse_grid_squared':minima}
 Path(__file__).with_name('RANK6_HALFPLANE_COEFFICIENTS.json').write_text(json.dumps(out,indent=2)+'\n')
 assert not bad
if __name__=='__main__':main()
