import QuarticResultant
import Mathlib.Tactic

namespace W91.PrimitiveExceptionalTraces

open W91.QuarticResultant

variable {K : Type*} [Field K]

/-- A primitive norm of order larger than two avoids the first two
trace factors in the eliminant. -/
theorem trace_ne_zero_and_two (t n : K)
    (hF : quartic t n = 0) (hG : exceptional t n = 0)
    (hn : n ≠ 0) (hone : n ≠ 1) (hminus : n ≠ -1) : t ≠ 0 ∧ t ≠ 2 := by
  constructor
  · rintro rfl
    have he : n * (n + 1) = 0 := by
      calc
        _ = -quartic 0 n := by unfold quartic; ring
        _ = 0 := by rw [hF, neg_zero]
    have h := (mul_eq_zero.mp he).resolve_left hn
    exact hminus (by linear_combination h)
  · rintro rfl
    have ha : (n - 1) * (n - 2) = 0 := by
      calc
        _ = -quartic 2 n := by unfold quartic; ring
        _ = 0 := by rw [hF, neg_zero]
    have hb : (n - 1) * (n - 8) = 0 := by
      calc
        _ = exceptional 2 n := by unfold exceptional; ring
        _ = 0 := hG
    have h2 := (mul_eq_zero.mp ha).resolve_left (sub_ne_zero.mpr hone)
    have h8 := (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr hone)
    have he : n * (n + 1) = 0 := by
      linear_combination (n + 4) * h2 - h8
    have h := (mul_eq_zero.mp he).resolve_left hn
    exact hminus (by linear_combination h)

/-- In characteristic two every common root with nonzero norm has norm one. -/
theorem norm_eq_one_of_two_eq_zero (t n : K) (h2 : (2 : K) = 0)
    (hn : n ≠ 0) (hF : quartic t n = 0) (hG : exceptional t n = 0) : n = 1 := by
  have hfg := traceFactor_eq_zero_of_common_root t n hF hG
  have hmod : traceFactor t = t ^ 5 * (t - 1) ^ 2 := by
    calc
      _ = t ^ 5 * (t - 1) ^ 2 -
          2 * t ^ 2 * (t ^ 4 + t ^ 3 + t ^ 2 - 13 * t + 2) := by
            unfold traceFactor
            ring
      _ = _ := by rw [h2]; ring
  rw [hmod] at hfg
  by_contra bad
  have hprod : n * (n - 1) ≠ 0 := mul_ne_zero hn (sub_ne_zero.mpr bad)
  have hsquare : (n - 1) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr bad)
  by_cases ht : t = 0
  · subst t
    apply hprod
    calc
      _ = -quartic 0 n - 2 * n := by unfold quartic; ring
      _ = 0 := by rw [hF, h2]; ring
  · have hm : t - 1 = 0 := by
      by_contra hh
      exact (mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ hh)) hfg
    rw [sub_eq_zero.mp hm] at hF
    apply hsquare
    calc
      _ = -quartic 1 n - 2 * n := by unfold quartic; ring
      _ = 0 := by rw [hF, h2]; ring

theorem residual_quartic (t n : K) (hF : quartic t n = 0)
    (hG : exceptional t n = 0) (hn : n ≠ 0) (hone : n ≠ 1) (hminus : n ≠ -1) :
    t ^ 4 - 2 * t ^ 3 - 5 * t ^ 2 - 12 * t + 2 = 0 := by
  obtain ⟨h0, h2⟩ := trace_ne_zero_and_two t n hF hG hn hone hminus
  have h := traceFactor_eq_zero_of_common_root t n hF hG
  unfold traceFactor at h
  exact (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (pow_ne_zero _ h0) (sub_ne_zero.mpr h2))

end W91.PrimitiveExceptionalTraces
