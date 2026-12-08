import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic

namespace Mordell82

abbrev Quad82 := Zsqrtd (82 : ℤ)

def eps82 : Quad82 := ⟨9,1⟩
def eps82Inv : Quad82 := ⟨-9,1⟩

theorem eps82_mul_inv : eps82 * eps82Inv = 1 := by decide

private def InClasses (u v x : Quad82) : Prop :=
  ∃ z : Quad82, x = z^3 ∨ x = z^3*u ∨ x = z^3*v

private theorem swapClasses {u v x : Quad82} (h : InClasses u v x) : InClasses v u x := by
  obtain ⟨z, hz | hz | hz⟩ := h
  · exact ⟨z, Or.inl hz⟩
  · exact ⟨z, Or.inr (Or.inr hz)⟩
  · exact ⟨z, Or.inr (Or.inl hz)⟩

private theorem stepClasses {u v x : Quad82} (hu : u*v=1) (h : InClasses u v x) :
    InClasses u v (x*u) := by
  obtain ⟨z, hz | hz | hz⟩ := h
  · exact ⟨z, Or.inr (Or.inl (by rw [hz]))⟩
  · refine ⟨z*u, Or.inr (Or.inr ?_)⟩
    calc
      x*u = z^3*u^2 := by rw [hz]; ring
      _ = z^3*u^2*(u*v) := by rw [hu, mul_one]
      _ = (z*u)^3*v := by ring
  · refine ⟨z, Or.inl ?_⟩
    rw [hz, mul_assoc, mul_comm v u, hu, mul_one]

private theorem conjugate_step {u v x : Quad82} (hu : u*v=1) (h : InClasses u v x) :
    InClasses u v (x*v) :=
  swapClasses (stepClasses (by rw [mul_comm]; exact hu : v*u=1) (swapClasses h))

private theorem reduce_abs (a b : ℤ) (hb : b ≠ 0)
    (hn : -1 ≤ a*a-82*b*b ∧ a*a-82*b*b ≤ 1) :
    |a-9*b| < |b| ∨ |a+9*b| < |b| := by
  have bp : 1 ≤ |b| := by have := abs_pos.mpr hb; omega
  have bn : 1 ≤ |b| * |b| := by nlinarith [mul_self_le_mul_self (show (0:ℤ) ≤ 1 by decide) bp]
  have hab : -1 ≤ |a| ^2-82 * |b| ^2 ∧ |a| ^2-82 * |b| ^2 ≤ 1 := by
    simp only [sq_abs]
    simpa only [sq, mul_assoc] using hn
  have low : 8 * |b| < |a| := by
    by_contra! h
    have hs := mul_self_le_mul_self (abs_nonneg a) h
    nlinarith [hab.1]
  have high : |a| < 10 * |b| := by
    by_contra! h
    have hs := mul_self_le_mul_self (show 0 ≤ 10 * |b| by positivity) h
    nlinarith [hab.2]
  by_cases ha : 0 ≤ a
  · by_cases hb' : 0 ≤ b
    · rw [abs_of_nonneg ha, abs_of_nonneg hb'] at low high
      left
      rw [abs_of_nonneg hb']
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · rw [abs_of_nonneg ha, abs_of_neg (lt_of_not_ge hb')] at low high
      right
      rw [abs_of_neg (lt_of_not_ge hb')]
      exact abs_lt.mpr ⟨by omega, by omega⟩
  · by_cases hb' : 0 ≤ b
    · rw [abs_of_neg (lt_of_not_ge ha), abs_of_nonneg hb'] at low high
      right
      rw [abs_of_nonneg hb']
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · rw [abs_of_neg (lt_of_not_ge ha), abs_of_neg (lt_of_not_ge hb')] at low high
      left
      rw [abs_of_neg (lt_of_not_ge hb')]
      exact abs_lt.mpr ⟨by omega, by omega⟩

private theorem int_height {a b : ℤ} (h : |a| < |b|) : a.natAbs < b.natAbs := by
  have hh : (a.natAbs : ℤ) < (b.natAbs : ℤ) := by simpa only [Int.natCast_natAbs] using h
  exact_mod_cast hh

private theorem unit_classes_aux (n : ℕ) :
    ∀ g : Quad82, g.im.natAbs = n → g.norm.natAbs = 1 → InClasses eps82 eps82Inv g := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro g hgt hnorm
    have habs : |g.norm| = 1 := by
      have h := congrArg (fun t : ℕ => (t : ℤ)) hnorm
      simpa only [Int.natCast_natAbs, Nat.cast_one] using h
    by_cases hzero : g.im = 0
    · have hn : |g.re*g.re| = 1 := by simpa [Zsqrtd.norm_def,hzero] using habs
      rw [abs_of_nonneg (mul_self_nonneg g.re)] at hn
      have hp : (g.re-1)*(g.re+1) = 0 := by nlinarith
      rcases mul_eq_zero.mp hp with p | p
      · have ha : g.re = 1 := by omega
        refine ⟨1, Or.inl ?_⟩
        rw [one_pow]
        exact Zsqrtd.ext (by simpa using ha) (by simpa using hzero)
      · have ha : g.re = -1 := by omega
        have hg : g = -1 := Zsqrtd.ext (by simpa using ha) (by simpa using hzero)
        exact ⟨-1, Or.inl (hg.trans (by decide))⟩
    · have hn : -1 ≤ g.re*g.re-82*g.im*g.im ∧ g.re*g.re-82*g.im*g.im ≤ 1 := by
        simpa only [Zsqrtd.norm_def] using abs_le.mp (le_of_eq habs)
      rcases reduce_abs g.re g.im hzero hn with smaller | smaller
      · have small : (g*eps82Inv).im.natAbs < n := by
          rw [← hgt]
          apply int_height
          change |g.re*1+g.im*(-9)| < |g.im|
          rw [show g.re*1+g.im*(-9) = g.re-9*g.im by ring]
          exact smaller
        have hunit : (g*eps82Inv).norm.natAbs = 1 := by
          rw [Zsqrtd.norm_mul, Int.natAbs_mul, hnorm, one_mul]
          decide
        have h' := stepClasses eps82_mul_inv (ih _ small _ rfl hunit)
        simpa only [mul_assoc, mul_comm eps82Inv eps82, eps82_mul_inv, mul_one] using h'
      · have small : (g*eps82).im.natAbs < n := by
          rw [← hgt]
          apply int_height
          change |g.re*1+g.im*9| < |g.im|
          rw [show g.re*1+g.im*9 = g.re+9*g.im by ring]
          exact smaller
        have hunit : (g*eps82).norm.natAbs = 1 := by
          rw [Zsqrtd.norm_mul, Int.natAbs_mul, hnorm, one_mul]
          decide
        have h' := conjugate_step eps82_mul_inv (ih _ small _ rfl hunit)
        simpa only [mul_assoc, eps82_mul_inv, mul_one] using h'

/-- Norm-one-in-absolute-value integral units occupy three cube classes. -/
theorem quad_unit_cube_classes (g : Quad82) (hg : g.norm.natAbs = 1) :
    ∃ z : Quad82, g = z^3 ∨ g = z^3*eps82 ∨ g = z^3*eps82Inv :=
  unit_classes_aux _ g rfl hg

/-- Cancel an arbitrary integral unit from a cubic principal generator. -/
theorem cube_up_to_quadratic_unit (α w g : Quad82)
    (hg : g.norm.natAbs = 1) (hw : w^3 = α*g) :
    ∃ z : Quad82, α = z^3 ∨ α = z^3*eps82 ∨ α = z^3*eps82Inv := by
  obtain ⟨u, rfl⟩ := Zsqrtd.norm_eq_one_iff.mp hg
  have invh : (↑(u⁻¹) : Quad82).norm.natAbs = 1 :=
    Zsqrtd.norm_eq_one_iff.mpr (u⁻¹).isUnit
  have ha : α = w^3*(↑(u⁻¹) : Quad82) := by rw [hw, mul_assoc]; simp
  obtain ⟨v, hv | hv | hv⟩ := quad_unit_cube_classes _ invh
  · exact ⟨w*v, Or.inl (by rw [ha,hv,mul_pow])⟩
  · refine ⟨w*v, Or.inr (Or.inl ?_)⟩
    rw [ha,hv,mul_pow,mul_assoc]
  · refine ⟨w*v, Or.inr (Or.inr ?_)⟩
    rw [ha,hv,mul_pow,mul_assoc]

end Mordell82

#print axioms Mordell82.quad_unit_cube_classes
#print axioms Mordell82.cube_up_to_quadratic_unit
