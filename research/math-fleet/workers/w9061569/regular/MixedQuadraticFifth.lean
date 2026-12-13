import Mathlib

namespace Erdos552

theorem mixed_quadratic_pair_energy (d t B x y : ℝ)
    (hs : x+y=t) (hx : x*x=t*x+d+B) (hy : y*y=t*y+d+B) :
    (x*x-d)^2+(y*y-d)^2=2*t*t*d+t^4+4*t*t*B+2*B^2 := by
  have hxx : x^2+y^2=t^2+2*(d+B) := by
    linear_combination hx+hy+t*hs
  have hx' : x*x-d=t*x+B := by linarith only [hx]
  have hy' : y*y-d=t*y+B := by linarith only [hy]
  rw [hx',hy']
  calc
    (t*x+B)^2+(t*y+B)^2 =
        t^2*(x^2+y^2)+2*t*B*(x+y)+2*B^2 := by ring
    _ = _ := by rw [hxx,hs]; ring

theorem mixed_quadratic_shifted_factor (X d t v B C : ℝ) :
    (X^2-t*X-(d+B))*(X^2-v*X-(d+C)) =
      (X^2-(d-1))^2-(t+v)*X*(X^2-(d-1))+
      (t*v-B-C-2)*X^2+(t*C+v*B+t+v)*X+
      (d+B)*(d+C)-(d-1)^2 := by ring

theorem mixed_quadratic_fifth_baseline (d s : ℝ) :
    (d*d+s)*(d*d+s-2*(s+d-1)) =
      d^4-2*d^3+2*d*d-s*s-2*d*s+2*s := by ring

theorem mixed_quadratic_offset_bound (t V B C K : ℝ)
    (ht : 0<t) (hV : 0<V) (hK : 0≤K)
    (hl : -K≤V*B+t*C) (hu : V*B+t*C≤K)
    (hd : B-C≤K) (hf : t*C-V*B≤K) :
    -K≤V*B ∧ (t+V)*B≤(t+1)*K := by
  have h := mul_le_mul_of_nonneg_left hd ht.le
  constructor <;> nlinarith only [hl,hu,hf,h]

theorem mixed_quadratic_limit_ledger (j t V B C alpha : ℝ)
    (h1 : 2*alpha=2*j+3/2-t*V)
    (h2 : (t+V)*(2*alpha-2-t*V)=2*(V*B+t*C)) :
    4*(V*B+t*C)=(t+V)*(4*j-1-4*t*V) := by
  linear_combination 2*(t+V)*h1-2*h2

theorem mixed_quadratic_sum_mod_four (j t V B C : ℤ)
    (h : 4*(V*B+t*C)=(t+V)*(4*j-1-4*t*V)) :
    (t+V)%4=0 := by
  have hh : t+V=4*((j-t*V)*(t+V)-(V*B+t*C)) := by
    linear_combination h
  omega

theorem mixed_quadratic_product_minimum (t V : ℤ)
    (ht : 0<t) (hV : 0<V) (hs : (t+V)%4=0) :
    3≤t*V := by
  by_contra! h
  have h1 : t≤t*V := by
    nlinarith only [mul_nonneg ht.le (show 0≤V-1 by omega)]
  have h2 : V≤t*V := by
    nlinarith only [mul_nonneg hV.le (show 0≤t-1 by omega)]
  have h3 : t≤2 := by omega
  have h4 : V≤2 := by omega
  interval_cases t <;> interval_cases V <;> norm_num at *

theorem mixed_quadratic_regular_impossible (j t V : ℤ)
    (h : 2*(t*V)=4*j+3) : False := by omega

end Erdos552
#print axioms Erdos552.mixed_quadratic_pair_energy
#print axioms Erdos552.mixed_quadratic_shifted_factor
#print axioms Erdos552.mixed_quadratic_fifth_baseline
#print axioms Erdos552.mixed_quadratic_offset_bound
#print axioms Erdos552.mixed_quadratic_limit_ledger
#print axioms Erdos552.mixed_quadratic_sum_mod_four
#print axioms Erdos552.mixed_quadratic_product_minimum
#print axioms Erdos552.mixed_quadratic_regular_impossible
