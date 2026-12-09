import Mathlib

namespace MathFleet.W104.ReciprocalCarry

/-- Integer polynomial identity behind the reciprocal-coordinate fold modulo q²-q+1. -/
theorem fold_identity (q P c : ℤ) :
    2*(q+1)*q^4*c + q^2*P - (q*(P-4*c)+(2*c-P)) =
    (q*q-q+1)*(P+2*c*q^3+4*c*q^2+2*c*q-2*c) := by
  ring

/-- The four corner bounds, expressed in positive distances to the endpoints. -/
theorem box_bounds (a b u v : ℤ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    let R := (a+u)*(b+v)
    let C := a*v+b*u-2*a*b
    let E := -a*v-b*u
    -2*R+8 ≤ C ∧ C ≤ R-4 ∧ -R < E ∧ E ≤ 2-(a+b+u+v) := by
  dsimp
  have hav : a+v-1 ≤ a*v := by
    nlinarith only [mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ v-1 by omega)]
  have hbu : b+u-1 ≤ b*u := by
    nlinarith only [mul_nonneg (show 0 ≤ b-1 by omega) (show 0 ≤ u-1 by omega)]
  have hab : 1 ≤ a*b := by
    nlinarith only [ha,hb,mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ b-1 by omega)]
  have huv : 1 ≤ u*v := by
    nlinarith only [hu,hv,mul_nonneg (show 0 ≤ u-1 by omega) (show 0 ≤ v-1 by omega)]
  have hav1 : 1 ≤ a*v := by omega
  have hbu1 : 1 ≤ b*u := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith only [hav1,hbu1,huv]
  · nlinarith only [hab,huv]
  · nlinarith only [hab,huv]
  · nlinarith only [hav,hbu]

theorem even_multiplier (q C E j : ℤ)
    (hq : ∃ u : ℤ, q = 2*u) (hE : ∃ v : ℤ, E = 2*v)
    (h : q*C+E = j*(q*q-q+1)) :
    ∃ w : ℤ, j = 2*w := by
  obtain ⟨u, rfl⟩ := hq
  obtain ⟨v, rfl⟩ := hE
  refine ⟨u*C+v-j*(2*u*u-u), ?_⟩
  nlinarith only [h]

theorem even_coefficient_gap (q c e : ℤ)
    (hq : 0 < q) (hlo : -2*q < e) (hhi : e < -2) :
    q*(2*c)+e < -2 ∨ 0 < q*(2*c)+e := by
  by_cases hc : c ≤ 0
  · left
    nlinarith only [hhi, mul_nonpos_of_nonneg_of_nonpos (le_of_lt hq) hc]
  · right
    have hc1 : 1 ≤ c := by omega
    nlinarith only [hlo, mul_nonneg (le_of_lt hq) (show 0 ≤ c-1 by omega)]

/-- Excludes both even multiples in the small reciprocal-band interval. -/
theorem no_small_multiple (q C E j : ℤ)
    (hq : 0 < q) (hS : 0 < q*q-q+1)
    (hElo : -2*q < E) (hEhi : E < -2)
    (hC : ∃ c : ℤ, C = 2*c)
    (hJ : ∃ w : ℤ, j = 2*w)
    (hlo : -4*(q*q-q+1) < q*C+E)
    (hhi : q*C+E < 2*(q*q-q+1))
    (heq : q*C+E = j*(q*q-q+1)) : False := by
  have hjlo : -4 < j := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_right h (le_of_lt hS)
    linarith only [hm, hlo, heq]
  have hjhi : j < 2 := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_right h (le_of_lt hS)
    linarith only [hm, hhi, heq]
  obtain ⟨w, hw⟩ := hJ
  have hj : j = 0 ∨ j = -2 := by omega
  obtain ⟨c, rfl⟩ := hC
  rcases hj with h | h
  · rw [h, zero_mul] at heq
    rcases even_coefficient_gap q c E hq hElo hEhi with hg | hg <;> linarith only [heq,hg]
  · rw [h] at heq
    have heq' : q*(2*(c+q-1))+E = -2 := by nlinarith only [heq]
    rcases even_coefficient_gap q (c+q-1) E hq hElo hEhi with hg | hg <;> linarith only [heq',hg]

end MathFleet.W104.ReciprocalCarry
