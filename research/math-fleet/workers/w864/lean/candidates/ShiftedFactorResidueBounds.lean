import OMAStatements.S_mse_3336724
import Mathlib.Tactic

namespace MathFleet.W864

/-- Two necessary size bounds for a proper factor congruent to one modulo g,
where s is the strictly positive representative of m modulo g. -/
theorem shifted_factor_residue_bounds :
  ∀ (g m d e s : ℤ), 0 < g → 0 < s → s ≤ g → 1 < d → 1 < e →
    d * e = g * m + 1 → g ∣ d - 1 → g ∣ m - s →
    (g + 1)^2 ≤ g * m + 1 ∧ g^2 * (s - 1) + g * s ≤ g * m := by
  intro g m d e s hg hs hsg hd he hde hdiv hres
  obtain ⟨a, ha⟩ := hdiv
  obtain ⟨c, hc⟩ := hres
  let b := m - a*e
  have hb : e-1=g*b := by
    dsimp [b]
    linear_combination hde - e*ha
  have ha1 : 1 ≤ a := by
    by_contra! h
    have h0 := mul_nonpos_of_nonneg_of_nonpos hg.le (show a ≤ 0 by omega)
    omega
  have hb1 : 1 ≤ b := by
    by_contra! h
    have h0 := mul_nonpos_of_nonneg_of_nonpos hg.le (show b ≤ 0 by omega)
    omega
  have eqn : g*m = g^2*a*b + g*(a+b) := by
    calc
      g*m = d*e-1 := by omega
      _ = (1+g*a)*(1+g*b)-1 := by rw [show d=1+g*a by omega, show e=1+g*b by omega]
      _ = _ := by ring
  have cancel : g*(m-(g*a*b+a+b))=0 := by linear_combination eqn
  have hm : m = g*a*b+a+b :=
    sub_eq_zero.mp ((mul_eq_zero.mp cancel).resolve_left hg.ne')
  have shift : a+b = s+g*(c-a*b) := by linear_combination hc-hm
  have sumlow : s ≤ a+b := by
    by_cases h : 0 ≤ c-a*b
    · nlinarith only [shift, mul_nonneg hg.le h]
    · have neg : c-a*b ≤ -1 := by omega
      have bad := mul_le_mul_of_nonneg_left neg hg.le
      nlinarith only [shift, bad, hsg, ha1, hb1]
  have prodlow : s-1 ≤ a*b := by
    nlinarith only [sumlow, mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)]
  have hdg : g+1 ≤ d := by
    nlinarith only [ha, mul_nonneg hg.le (sub_nonneg.mpr ha1)]
  have heg : g+1 ≤ e := by
    nlinarith only [hb, mul_nonneg hg.le (sub_nonneg.mpr hb1)]
  constructor
  · calc
      (g+1)^2 = (g+1)*(g+1) := by ring
      _ ≤ d*e := mul_le_mul hdg heg (by omega) (by omega)
      _ = g*m+1 := hde
  · have h1 := mul_le_mul_of_nonneg_left prodlow (sq_nonneg g)
    have h2 := mul_le_mul_of_nonneg_left sumlow hg.le
    nlinarith only [eqn, h1, h2]

end MathFleet.W864
