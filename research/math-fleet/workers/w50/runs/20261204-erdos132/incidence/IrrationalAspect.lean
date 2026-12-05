import GaussianDyadic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith

namespace Erdos132.IrrationalAspect

open GaussianDyadic (Site normSq)

def firstSquare (x y : Site) : ℤ := (x.1-y.1)^2

def secondSquare (x y : Site) : ℤ := (x.2-y.2)^2

noncomputable def form (ratio : ℝ) (x y : Site) : ℝ :=
  (firstSquare x y : ℝ) + ratio * (secondSquare x y : ℝ)

/-- An irrational rectangular aspect makes the two integer square contributions
individually recoverable from their weighted sum. -/
theorem integer_coefficients {r : ℝ} (hr : Irrational r) {a b c d : ℤ}
    (h : (a : ℝ) + r*b = c + r*d) : a = c ∧ b = d := by
  by_cases hbd : b = d
  · subst d
    refine ⟨?_, rfl⟩
    exact_mod_cast (show (a : ℝ) = c by linarith only [h])
  · exfalso
    apply hr.ne_rational (c-a) (b-d)
    have nz : ((b-d : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hbd
    apply (eq_div_iff nz).mpr
    push_cast
    nlinarith only [h]

theorem recover_squares {r : ℝ} (hr : Irrational r) (x y u v : Site)
    (h : form r x y = form r u v) :
    firstSquare x y = firstSquare u v ∧ secondSquare x y = secondSquare u v :=
  integer_coefficients hr h

theorem equal_norm {r : ℝ} (hr : Irrational r) (x y u v : Site)
    (h : form r x y = form r u v) : normSq x y = normSq u v := by
  obtain ⟨h₁,h₂⟩ := recover_squares hr x y u v h
  exact congrArg₂ (· + ·) h₁ h₂

end Erdos132.IrrationalAspect

#print axioms Erdos132.IrrationalAspect.integer_coefficients
#print axioms Erdos132.IrrationalAspect.equal_norm
