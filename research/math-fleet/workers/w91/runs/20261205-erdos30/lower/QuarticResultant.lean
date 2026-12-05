import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! An explicit universal eliminant for the two trace and norm equations. -/

namespace W91.QuarticResultant

open Polynomial

variable {R : Type*} [CommRing R]

def quartic (t n : R) : R := n*t^2 - n^2 - n - t

def exceptional (t n : R) : R := t^3 - 5*n*t + n + n^2

def traceFactor (t : R) : R := t^2*(t-2)*(t^4 - 2*t^3 - 5*t^2 - 12*t + 2)

/-- A Bezout certificate, with no division or restriction on characteristic. -/
theorem bezout (t n : R) :
    traceFactor t =
      (-(quartic t n + exceptional t n) + 2*(t^3-t) + (t^2-5*t)*(t^2-1)) *
        (quartic t n + exceptional t n) - (t^2-5*t)^2 * quartic t n := by
  unfold traceFactor quartic exceptional
  ring

theorem traceFactor_eq_zero_of_common_root (t n : R)
    (hF : quartic t n = 0) (hG : exceptional t n = 0) : traceFactor t = 0 := by
  rw [bezout t n, hF, hG]
  ring

/-- The trace eliminant as a polynomial over the ambient commutative ring. -/
noncomputable def eliminant (R : Type*) [CommRing R] : R[X] :=
  X^7 - C 4 * X^6 - X^5 - C 2 * X^4 + C 26 * X^3 - C 4 * X^2

theorem eliminant_eval (t : R) : (eliminant R).eval t = traceFactor t := by
  simp [eliminant, traceFactor]
  ring

theorem eliminant_coeff_seven : (eliminant R).coeff 7 = 1 := by
  simp [eliminant]

theorem eliminant_natDegree [Nontrivial R] : (eliminant R).natDegree = 7 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    have h (j : ℕ) (hj : j ≤ 7) : k ≠ j := by omega
    simp [eliminant, h 7 (by decide), h 6 (by decide), h 5 (by decide),
      h 4 (by decide), h 3 (by decide), h 2 (by decide)]
  · rw [eliminant_coeff_seven]
    exact one_ne_zero

theorem eliminant_monic [Nontrivial R] : (eliminant R).Monic := by
  change (eliminant R).leadingCoeff = 1
  rw [← Polynomial.coeff_natDegree, eliminant_natDegree, eliminant_coeff_seven]

end W91.QuarticResultant
