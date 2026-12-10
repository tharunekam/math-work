import Mathlib

namespace Erdos552

/-- An integer multiple of q with bounded error cannot lie strictly between
the zero and first positive multiple. -/
theorem unit_slack_quantized_budget (q K x a : ℤ) (hK : 0 ≤ K)
    (hq : K < q) (hx : 0 ≤ x) (hsmall : x < q - K)
    (hlo : -K ≤ x - a*q) (hhi : x-a*q ≤ K) :
    a = 0 ∧ x ≤ K := by
  have hqn : 0 ≤ q := by omega
  have ha : a = 0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with hneg | hpos
    · have hm := mul_le_mul_of_nonneg_right (show a ≤ -1 by omega) hqn
      nlinarith only [hm, hx, hhi, hq]
    · have hm := mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) hqn
      nlinarith only [hm, hsmall, hlo]
  exact ⟨ha, by simpa [ha] using hhi⟩

/-- Exact factor of the old optimized gap for the new positive-slack family. -/
theorem unit_slack_family_factor (u w : ℤ) :
    let t := 2*u*(u-1)+2
    let s := 1+t+t*(t-u)
    let Q := t*(t+1)+t*w^2+(2*(s-1)-2*t^2-3*t)*w
    2*Q-(t-2*w)*(t-2*w+2) =
      4+4*(u-1)*(w-u)*(u*(w-u+1)-2) := by
  dsimp
  ring

/-- Every integral comparison variable has strictly positive old scalar gap. -/
theorem unit_slack_all_scalar_gap (u w : ℤ) (hu : 3 ≤ u) :
    0 ≤ (u-1)*(w-u)*(u*(w-u+1)-2) := by
  have hpos : 0 ≤ u-1 := by omega
  by_cases hw : w ≤ u-1
  · have ha : w-u ≤ 0 := by omega
    have hb : u*(w-u+1)-2 ≤ 0 := by
      have h := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ u by omega)
        (show w-u+1 ≤ 0 by omega)
      omega
    have h := mul_nonneg_of_nonpos_of_nonpos ha hb
    simpa [mul_assoc] using mul_nonneg hpos h
  · have ha : 0 ≤ w-u := by omega
    have hb : 0 ≤ u*(w-u+1)-2 := by
      have h := mul_le_mul_of_nonneg_left (show 1 ≤ w-u+1 by omega)
        (show 0 ≤ u by omega)
      omega
    have h := mul_nonneg ha hb
    simpa [mul_assoc] using mul_nonneg hpos h

/-- The split ledger after the two vacancy deviations have opposite sum. -/
theorem unit_slack_vacancy_defect (x y r V : ℤ)
    (hsum : x+y = -2*r)
    (hquad : x*(x-1)+y*(y-1)+V = 2*r*(r+1)+2) :
    (x+r)^2+(y+r)^2+V = 2 := by
  linear_combination hquad + (2*r+1)*hsum

/-- The only vacancy deviations compatible with total excess two. -/
theorem unit_slack_vacancy_cases (x y V : ℤ) (hV : 0 ≤ V)
    (hsum : x+y = 0) (hquad : x^2+y^2+V = 2) :
    (x = 0 ∧ y = 0 ∧ V = 2) ∨
    (x = 1 ∧ y = -1 ∧ V = 0) ∨
    (x = -1 ∧ y = 1 ∧ V = 0) := by
  have hlo : -1 ≤ x := by
    by_contra h
    have h' : x ≤ -2 := by omega
    have hm := mul_nonneg (show 0 ≤ -x-2 by omega) (show 0 ≤ -x+2 by omega)
    nlinarith only [hm, hquad, hV, sq_nonneg y]
  have hhi : x ≤ 1 := by
    by_contra h
    have h' : 2 ≤ x := by omega
    have hm := mul_nonneg (show 0 ≤ x-2 by omega) (show 0 ≤ x+2 by omega)
    nlinarith only [hm, hquad, hV, sq_nonneg y]
  rcases (show x = -1 ∨ x = 0 ∨ x = 1 by omega) with h | h | h
  · have hy : y = 1 := by omega
    subst x; subst y
    norm_num at hquad
    exact Or.inr (Or.inr ⟨rfl, rfl, by omega⟩)
  · have hy : y = 0 := by omega
    subst x; subst y
    norm_num at hquad
    exact Or.inl ⟨rfl, rfl, by omega⟩
  · have hy : y = -1 := by omega
    subst x; subst y
    norm_num at hquad
    exact Or.inr (Or.inl ⟨rfl, rfl, by omega⟩)

/-- Zero off-diagonal two-step count forbids a common positive quotient entry. -/
theorem unit_slack_zero_product (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a*b ≤ 0) : a = 0 ∨ b = 0 :=
  mul_eq_zero.mp (le_antisymm h (mul_nonneg ha hb))

/-- Any occupied class can have at most three neighbors per row in the
two vacancy classes, under the excess-two row bounds. -/
theorem unit_slack_vrow_cap (u r n : ℤ) (hu : 8 ≤ u)
    (hr : r = (u-1)^2) (h : (r+1)*n ≤ 3*r+4*u+1) : n ≤ 3 := by
  have hm := mul_nonneg (show 0 ≤ u-8 by omega) (show 0 ≤ u+2 by omega)
  have hR : 4*u-3 < r := by nlinarith only [hm, hr]
  by_contra hn
  have hn' : 4 ≤ n := by omega
  have hmul := mul_nonneg (show 0 ≤ r+1 by omega) (show 0 ≤ n-4 by omega)
  nlinarith only [hmul, h, hR]

/-- The vacancy row demand exceeds all available zero-deviation classes. -/
theorem unit_slack_v0_capacity (u r : ℤ) (hu : 8 ≤ u)
    (hr : r = (u-1)^2) : 3*(2*u-1) < r := by
  have hm := mul_nonneg (show 0 ≤ u-8 by omega) (show 0 ≤ u by omega)
  nlinarith only [hm, hr]

/-- A zero-shift vacancy with no anomalous occupied neighbor needs r zero rows. -/
theorem unit_slack_zero_vacancy_row (u r n l0 l1 : ℤ) (hr : 2 ≤ r)
    (h0 : 0 ≤ l0) (h1 : 0 ≤ l1)
    (hdeg : n+l0+l1 = r+u)
    (hweight : l1 = r*(n-u+1)+1) :
    n = u-1 ∧ l0 = r ∧ l1 = 1 := by
  have hupper : n ≤ u-1 := by
    by_contra h
    have h' : u ≤ n := by omega
    have hm := mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ n-u by omega)
    nlinarith only [hm, hdeg, hweight, h0, h']
  have hlower : u-1 ≤ n := by
    by_contra h
    have h' : n ≤ u-2 := by omega
    have hm := mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ u-2-n by omega)
    nlinarith only [hm, hweight, h1, hr]
  have hn : n = u-1 := by omega
  have hl : l1 = 1 := by rw [hn] at hweight; nlinarith only [hweight]
  exact ⟨hn, by omega, hl⟩

/-- The two opposite-shift vacancies cannot have a positive mutual entry. -/
theorem unit_slack_crossed_vacancies (u r n lhi llo : ℤ)
    (hu : 2 ≤ u) (hr : 2 ≤ r)
    (hhi : lhi ≤ r+u+1-n) (hlo : 0 ≤ llo)
    (hH : lhi = r*(n-u+1)+1+u+n)
    (hL : llo = r*(n-u+1)+1-u-n) : False := by
  have hn : n ≤ u-1 := by
    by_contra h
    have h' : u ≤ n := by omega
    have hm := mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ n-u by omega)
    nlinarith only [hm, hH, hhi, h', hu]
  have hm := mul_nonneg (show 0 ≤ r-1 by omega) (show 0 ≤ u-1-n by omega)
  nlinarith only [hm, hL, hlo, hu]

/-- The lower-shift vacancy without a mutual entry needs r zero rows. -/
theorem unit_slack_low_vacancy_row (u r n l0 l1 : ℤ) (hr : 2 ≤ r)
    (h0 : 0 ≤ l0) (h1 : 0 ≤ l1)
    (hdeg : n+l0+l1 = r+u-1)
    (hweight : l1 = r*(n-u+1)+1-u+n) :
    n = u-1 ∧ l0 = r ∧ l1 = 0 := by
  have hupper : n ≤ u-1 := by
    by_contra h
    have h' : u ≤ n := by omega
    have hm := mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ n-u by omega)
    nlinarith only [hm, hdeg, hweight, h0, h']
  have hlower : u-1 ≤ n := by
    by_contra h
    have h' : n ≤ u-2 := by omega
    have hm := mul_nonneg (show 0 ≤ r+1 by omega) (show 0 ≤ u-2-n by omega)
    nlinarith only [hm, hweight, h1, hr]
  have hn : n = u-1 := by omega
  have hl : l1 = 0 := by rw [hn] at hweight; nlinarith only [hweight]
  exact ⟨hn, by omega, hl⟩

end Erdos552

#print axioms Erdos552.unit_slack_quantized_budget
#print axioms Erdos552.unit_slack_family_factor
#print axioms Erdos552.unit_slack_all_scalar_gap
#print axioms Erdos552.unit_slack_vacancy_defect
#print axioms Erdos552.unit_slack_vacancy_cases
#print axioms Erdos552.unit_slack_zero_product
#print axioms Erdos552.unit_slack_vrow_cap
#print axioms Erdos552.unit_slack_v0_capacity
#print axioms Erdos552.unit_slack_zero_vacancy_row
#print axioms Erdos552.unit_slack_crossed_vacancies
#print axioms Erdos552.unit_slack_low_vacancy_row
