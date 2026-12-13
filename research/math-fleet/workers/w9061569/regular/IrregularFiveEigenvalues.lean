import Mathlib

namespace Erdos552

theorem irregular_five_degree_cap (d D N : ℤ)
    (hd : 5 ≤ d) (hN : 2*N ≤ 2*d*d+d+2)
    (hlocal : D*(d-1) ≤ N-1) : D ≤ d+1 := by
  by_contra! h
  have hD : d+2 ≤ D := by omega
  have hprod := mul_nonneg (show 0 ≤ D-d-2 by omega)
    (show 0 ≤ d-1 by omega)
  have hl : (d+2)*(d-1) ≤ D*(d-1) := by nlinarith only [hprod]
  have hb := le_trans hl hlocal
  nlinarith only [hd,hN,hb]

theorem irregular_five_unimodular (K x y : ℤ) :
    K*(K+2)-(K+1)^2 = -1 ∧
    K*(y-x)+(x-K*(y-x)) = x ∧
    (K+1)*(y-x)+(x-K*(y-x)) = y := by
  constructor
  · ring
  constructor <;> ring

theorem irregular_five_gram_pair (s t u v : ℝ) :
    s^2*v^2+t^2*u^2-2*s*t*u*v = (s*v-t*u)^2 := by ring

theorem irregular_five_quotient_lower_left (d a r w : ℤ) :
    (d*d+r+w*(d+w)) + a*(d+w)-d =
      d*d+d*(w+a-1)+w*w+a*w+r := by ring

theorem irregular_five_norm_ledger (n ss st tt p q : ℝ)
    (h : p*q = st^2-ss*tt) (hn : n ≠ 0) :
    -(p*q)/n^2 = (ss/n)*(tt/n)-(st/n)^2 := by
  rw [h]
  field_simp
  <;> ring

theorem irregular_five_quarter_gap (z : ℤ) :
    ¬ (2/3 < (z : ℝ) ∧ (z : ℝ) < 5/6) := by
  intro h
  have hl : (0 : ℝ) < (z : ℝ) := by linarith [h.1]
  have hu : (z : ℝ) < (1 : ℝ) := by linarith [h.2]
  have hl' : 0 < z := by exact_mod_cast hl
  have hu' : z < 1 := by exact_mod_cast hu
  omega

theorem irregular_five_norm_gap (w a k : ℤ) (alpha error : ℝ)
    (ha : |alpha-1/2| ≤ 1/100)
    (he : |error| ≤ 1/100)
    (h : (w : ℝ)+(a : ℝ)-(k : ℝ) =
      2*alpha-alpha^2+error) : False := by
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp he
  have hsq : (alpha-1/2)^2 ≤ 1/10000 := by
    have hp := mul_nonneg (show 0 ≤ 1/100-(alpha-1/2) by linarith [h1.2])
      (show 0 ≤ 1/100+(alpha-1/2) by linarith [h1.1])
    nlinarith
  have hlo : (2/3 : ℝ) < ((w+a-k : ℤ) : ℝ) := by
    push_cast
    nlinarith [h1.1,h1.2,h2.1,h2.2,hsq]
  have hhi : ((w+a-k : ℤ) : ℝ) < (5/6 : ℝ) := by
    push_cast
    nlinarith [h1.1,h1.2,h2.1,h2.2,sq_nonneg (alpha-1/2)]
  exact irregular_five_quarter_gap (w+a-k) ⟨hlo,hhi⟩

end Erdos552

#print axioms Erdos552.irregular_five_degree_cap
#print axioms Erdos552.irregular_five_unimodular
#print axioms Erdos552.irregular_five_gram_pair
#print axioms Erdos552.irregular_five_quotient_lower_left
#print axioms Erdos552.irregular_five_norm_ledger
#print axioms Erdos552.irregular_five_quarter_gap
#print axioms Erdos552.irregular_five_norm_gap
