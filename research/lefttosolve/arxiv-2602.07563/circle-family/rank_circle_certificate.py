"""Exact isolating interval and robust modulus certificate at an algebraic radius.
The only packing is the bivariate product of many small signed integer
coefficients approximating exact Cayley coefficients with rigorous errors.
"""
from rank_circle_family import offset,degree as d,rank,square,actual
from math import comb
from fractions import Fraction as F
from pathlib import Path
import json,sys,subprocess
def val(p,x):
 a=0
 for c in reversed(p):a=a*x+c
 return a
def taylor(p,x):
 return [sum(p[j]*comb(j,k)*x**(j-k) for j in range(k,len(p))) for k in range(len(p))]
def binom_matrix():
 return [[sum((-1)**(k-l)*comb(k,l)*comb(d-k,r-l) for l in range(max(0,r-d+k),min(k,r)+1))
          for k in range(d+1)] for r in range(d+1)]
def main():
 base=offset();p=square();E=(d+1)**3
 T=2**d*sum(abs(v)*2**i for row in base.values() for i,v in enumerate(row))
 l=F(1);h=1+F(1,rank*(rank-2));assert val(p,l)>0>val(p,h)
 for _ in range(12):
  x=(l+h)/2
  if val(p,x)>0:l=x
  else:h=x
 initial=(l,h)
 dy=taylor([j*p[j] for j in range(1,len(p))],l)
 assert dy[0]+sum(abs(dy[i])*(h-l)**i for i in range(1,len(dy)))<0
 while 16*d*T*T*(h-l)>=1:
  x=(l+h)/2
  if val(p,x)>0:l=x
  else:h=x
 assert val(p,l)>0>val(p,h)
 Q=1<<(64*(((32*E*(T+1)).bit_length()+63)//64))
 K=binom_matrix();A,D=l.numerator,l.denominator;pw=[A**k*D**(d-k) for k in range(d+1)];scale=D**d
 cc=[{key:(sum(row[k]*v[k]*pw[k] for k in range(d+1))*Q)//scale for key,v in base.items()} for row in K]
 # Top coefficient is V(r), the exceptional point not hit by finite t.
 # The square coefficient at the exact radius is zero by definition.
 endmin=min(x for k,x in cc[-1].items() if k!=(0,0))
 arcdelta=2*d*T*T*(h-l)+2*T*F(E,Q)+F(E,Q)**2
 realdelta=d*T*(h-l)+F(1,Q)
 assert F(endmin,Q)>realdelta
 total=sum(abs(x) for q in cc for x in q.values())
 bits=(2*total*total+1).bit_length();mask=(1<<bits)-1;high=1<<(bits-1);width=2*d+1
 if len(sys.argv)>2:
  prog=Path(sys.argv[2]).resolve()
  # Round up to whole machine words; does not change any recovered coefficient.
  wordbits=64*((bits+63)//64)
  payload=f'{d} {wordbits} '+' '.join(str(q[a,b]) for q in cc for a in range(d+1) for b in range(d+1))
  rr=subprocess.run([str(prog)],input=payload,text=True,capture_output=True,check=True)
  minima=rr.stdout.splitlines()
  assert len(minima)==d and all(F(int(x),Q*Q)>arcdelta for x in minima)
  bits=wordbits
 else:
  P=[sum(v<<(bits*(a+width*b)) for (a,b),v in q.items()) for q in cc]
  minima=[]
  for j in range(d): # no need to expand the leading square, always nonnegative
   v=sum(((-1)**(j+s))*P[s]*P[2*j-s] for s in range(max(0,2*j-d),min(d,2*j)+1))
   least=None
   for i in range(width**2):
    z=v&mask
    if z>=high:z-=mask+1
    v=(v-z)>>bits;least=z if least is None else min(least,z)
   assert v==0 and F(least,Q*Q)>arcdelta,(j,least,arcdelta)
   minima.append(str(least));print('certified order',j,flush=True)
 data={'rank':rank,'radius_polynomial_ascending':p,'initial_isolating_bracket':list(map(str,initial)),
   'transport_left':str(l),'transport_right':str(h),'radius_approx':float(l),'global_l1_majorant':str(T),
   'fixed_grid_bits':Q.bit_length()-1,'Kronecker_bits':bits,'denominator_for_end_minimum':str(Q),
   'denominator_for_arc_minima':str(Q*Q),'least_nonconstant_V_at_l_grid':str(endmin),
   'all_arc_minima':minima,'absolute_arc_coefficient_error_upper':str(arcdelta),
   'absolute_endpoint_coefficient_error_upper':str(realdelta),'all_arc_coefficients_positive':d*width**2,
   'off_square_endpoint_coefficients_positive':(d+1)**2-1,'raw_polynomial_terms':len(actual())}
 Path(__file__).with_name(f'RANK{rank}_SHARP_COEFFICIENTS'+('_GMP' if len(sys.argv)>2 else '')+'.json').write_text(json.dumps(data,indent=2)+'\n')
 print('certified',data['radius_approx'],data['all_arc_coefficients_positive'])
if __name__=='__main__':main()
