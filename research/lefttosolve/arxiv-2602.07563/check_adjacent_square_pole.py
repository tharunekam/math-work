"""Independent exact checks of all-rank identities in the square adjacent-pole proof."""
from fractions import Fraction as F
from math import comb
import json
from pathlib import Path
def run(K=65):
 cases=0
 for k in range(3,K+1):
  v=F(1,k*(k-2))
  rawpoles=sorted(F(a*b,k*(k-a-b)) for a in range(k) for b in range(k-a) if a*b)
  assert rawpoles[0]==v and rawpoles.count(v)==1
  assert sum(a*b==0 for a in range(k) for b in range(k-a))==2*k-1
  old=F(0)
  for i in range(1,k-1):
   x=1-F(1,i)-F(k-i,i*k)/v
   assert x==F((k-1)*(i-k+1),i)<0
   old=(old+F(i,k))/x
  b=old+F(k-1,k)
  assert b==F(k-2,k-1)**(k-2)>0
  coeff=[F(1)]
  for d in range(2,k):
   xx=1-F(d,k-1)-F(d,(k-1)*k)/v
   assert xx==1-d
   coeff.append(coeff[-1]*F(k-d,k)/xx)
  assert all(t==F((-1)**j*comb(k-2,j),k**j) for j,t in enumerate(coeff))
  assert sum(coeff)==F(k-1,k)**(k-2)
  residue=(b*v*F(k-1,k-2))*sum(coeff)
  assert residue==v*F(k-1,k-2)*F(k-2,k)**(k-2)>0
  # Reduced induction inequality for the bilateral complex cap; boundary rows included.
  for i in range(1,k):
   ell=k-i
   for d in range(1,i+1):
    assert F(ell,ell+1)**d+F(3*d*ell,2)<=3*d*ell-1
    tail=F(13*ell,10) if d==1 else F(87*ell,20)
    assert F(ell,ell+1)**d+tail<=F(14*d*ell,5)-1
    cases+=1
 return dict(scope='Exact regression examples for analytic all-rank proof; not a Lean/tgt verdict',
     square_ranks=[3,K],rank_count=K-2,checked_majorant_rows=cases,
     origin_pole_order='2k-1',next_pole_offset='1/[k(k-2)]',
     positive_adjacent_residue='v2*(k-1)/(k-2)*((k-2)/k)^(k-2)',
     lower_complex_cap_radius='5/[14k(k-1)]',lower_bound_abs_S='1/871',
     first_positive_numerator_zero_offset='5/[14k(k-1)] < r_k - 1 < 1/[k(k-2)]')
if __name__=='__main__':
 p=Path(__file__).with_name('ROOT_ADJACENT_SQUARE_REVIEW.json')
 p.write_text(json.dumps(run(),indent=2)+'\n')
 print(p.read_text())
