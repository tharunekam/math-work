"""Direct boundary modulus of the rank-six family in three positive variables.
On the Cayley boundary the squared modulus is even; inspect all of its
M,N,t^2 coefficients by signed carry-free bivariate Kronecker packing.
"""
from rank6_coefficients import degree as d,offset,actual
from math import comb,gcd
from fractions import Fraction
import sys,json,hashlib
from pathlib import Path
def run(radius):
 A,D=radius.numerator,radius.denominator
 c=offset()
 kr=[[sum((-1)**(k-l)*comb(k,l)*comb(d-k,r-l) for l in range(max(0,r-d+k),min(k,r)+1))
         for k in range(d+1)] for r in range(d+1)]
 polys=[{key:sum(row[k]*A**k*D**(d-k)*v[k] for k in range(d+1))
           for key,v in c.items()} for row in kr]
 g=gcd(*(x for p in polys for x in p.values()))
 polys=[{k:x//g for k,x in p.items()} for p in polys]
 T=sum(abs(x) for p in polys for x in p.values())
 bits=(2*T*T+1).bit_length();mask=(1<<bits)-1;mid=1<<(bits-1);w=2*d+1
 P=[sum(v<<(bits*(a+w*b)) for (a,b),v in p.items()) for p in polys]
 ans=[]
 for j in range(d+1):
  q=sum(((-1)**(j+s))*P[s]*P[2*j-s] for s in range(max(0,2*j-d),min(2*j,d)+1))
  coeff=[]
  for b in range(w):
   for a in range(w):
    z=q&mask
    if z>=mid:z-=mask+1
    q=(q-z)>>bits;coeff.append(z)
  assert q==0
  ans.append((min(coeff),sum(x<0 for x in coeff),sum(x==0 for x in coeff)))
 print('radius',radius,'count terms',len(actual()),'rows',[(i,p[1],p[2]) for i,p in enumerate(ans)],flush=True)
 return {'radius':str(radius),'raw_terms':len(actual()),'degree':d,'positive_scale_divided':str(g),'carry_free_digit_width':bits,'orders':[{'j':i,'minimum':str(x[0]),'negative':x[1],'zero':x[2]} for i,x in enumerate(ans)]}
if __name__=='__main__':
 out=[run(Fraction(a)) for a in sys.argv[1:]]
 Path(__file__).with_name('RANK6_CIRCLE_COEFFICIENTS.json').write_text(json.dumps(out,indent=2)+'\n')
