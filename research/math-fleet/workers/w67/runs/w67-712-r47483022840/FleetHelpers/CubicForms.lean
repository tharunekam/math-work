import FleetHelpers.TemplateForms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace FleetHelpers.CubicForms
open scoped BigOperators
variable {I J : Type*} [Fintype I] [Fintype J]

def score (A : I → I → I → ℤ) (x : I → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, (A i j k : ℝ) * x i * x j * x k

/-- Integer mixed coefficients on a finite set of generating rays imply
the 5/9 bound throughout their normalized cone. -/
theorem upper (A : I → I → I → ℤ) (r : J → I → ℤ) (x : I → ℝ)
    (inside : FleetHelpers.ConeCertificates.generated (fun a i => (r a i : ℝ)) x)
    (mass : ∑ i, x i = 1)
    (cert : ∀ a b c, 0 ≤ ∑ i, ∑ j, ∑ k,
      (5 - 9 * A i j k) * r a i * r b j * r c k) :
    score A x ≤ 5 / 9 := by
  have vertices (a b c : J) : 0 ≤ ∑ i, ∑ j, ∑ k,
      (5 - 9 * (A i j k : ℝ)) * (r a i : ℝ) * (r b j : ℝ) * (r c k : ℝ) := by
    exact_mod_cast cert a b c
  have h := FleetHelpers.TemplateForms.cubic_certificate (fun i j k => 5 - 9 * (A i j k : ℝ))
    (fun a i => (r a i : ℝ)) x inside vertices
  have split (i j k : I) : (5 - 9 * (A i j k : ℝ)) * x i * x j * x k =
      5 * x i * x j * x k - 9 * ((A i j k : ℝ) * x i * x j * x k) := by ring
  simp_rw [split] at h
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, mass, mul_one] at h
  unfold score
  linarith
end FleetHelpers.CubicForms
