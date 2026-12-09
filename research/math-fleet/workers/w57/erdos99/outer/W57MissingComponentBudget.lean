import Mathlib

/-!
# Exact lattice missing components and face incidence

Candidate arithmetic interfaces only; not compiled.
The geometric assertions are separate obligations in FINITE-MISSING-COMPONENT-EXCHANGE.md.
All counts are natural numbers and the conclusions avoid truncated subtraction.
-/

namespace W57.MissingComponentBudget

theorem face_injection_budget
    (m n N f₀ f₁ f₂ : ℕ)
    (hinj : n ≤ m + f₀)
    (hinc : 6 * m = f₁ + 2 * f₂)
    (hface : f₀ + f₁ + f₂ ≤ 2 * N) :
    5 * m + n ≤ 2 * N + f₂ := by
  omega

theorem bounded_face_budget
    (m e c faces finiteComponents τ : ℕ)
    (heuler : e + c = m + faces)
    (hinj : faces ≤ finiteComponents)
    (hopt : finiteComponents + 1 ≤ τ) :
    e + c + 1 ≤ m + τ := by
  omega

theorem optimizer_phase_budget
    (m n N e c f₀ f₁ f₂ τ : ℕ)
    (hinj : n ≤ m + f₀)
    (hinc : 6 * m = f₁ + 2 * f₂)
    (hface : f₀ + f₁ + f₂ ≤ 2 * N)
    (hedge : f₂ = 2 * e)
    (hcycles : e + c + 1 ≤ m + τ) :
    3 * m + n + 2 * c + 2 ≤ 2 * N + 2 * τ := by
  have h := face_injection_budget m n N f₀ f₁ f₂ hinj hinc hface
  omega

theorem occupancy_error_budget
    (m n N e c f₀ f₁ f₂ τ error : ℕ)
    (hinj : n ≤ m + f₀)
    (hinc : 6 * m = f₁ + 2 * f₂)
    (hface : f₀ + f₁ + f₂ ≤ 2 * N)
    (hedge : f₂ = 2 * e)
    (hcycles : e + c + 1 ≤ m + τ)
    (hsize : N ≤ n + error) :
    3 * m + 2 * c + 2 ≤ n + 2 * error + 2 * τ := by
  have h := optimizer_phase_budget m n N e c f₀ f₁ f₂ τ
    hinj hinc hface hedge hcycles
  omega

end W57.MissingComponentBudget
