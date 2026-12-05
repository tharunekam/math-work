import FleetHelpers.ConeCertificates
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Ring

noncomputable section
namespace FleetHelpers.TemplateForms
open scoped BigOperators
variable {I J : Type*} [Fintype I] [Fintype J]

def coord (i : I) : (I → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i

def pairTerm (i j : I) : (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] ℝ :=
  (coord i).smulRight (coord j)

def tripleTerm (i j k : I) :
    (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] ℝ :=
  (coord i).smulRight (pairTerm j k)

def pairForm (B : I → I → ℝ) :
    (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, ∑ j, (B i j) • pairTerm i j

def cubicForm (A : I → I → I → ℝ) :
    (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] (I → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, ∑ j, ∑ k, (A i j k) • tripleTerm i j k

theorem pair_apply (B : I → I → ℝ) (u v : I → ℝ) :
    pairForm B u v = ∑ i, ∑ j, B i j * u i * v j := by
  simp only [pairForm,pairTerm,coord,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.smulRight_apply,LinearMap.proj_apply,smul_eq_mul,mul_assoc]

theorem cubic_apply (A : I → I → I → ℝ) (u v w : I → ℝ) :
    cubicForm A u v w = ∑ i, ∑ j, ∑ k, A i j k * u i * v j * w k := by
  simp only [cubicForm,tripleTerm,pairTerm,coord,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.smulRight_apply,LinearMap.proj_apply,smul_eq_mul,mul_assoc]

/-- Nonnegative evaluations on pairs of generators certify the quadratic on the cone. -/
theorem pair_certificate (B : I → I → ℝ) (r : J → I → ℝ) (x : I → ℝ)
    (hx : FleetHelpers.ConeCertificates.generated r x)
    (checked : ∀ a b, 0 ≤ ∑ i, ∑ j, B i j*r a i*r b j) :
    0 ≤ ∑ i, ∑ j, B i j*x i*x j := by
  rw [← pair_apply]
  apply FleetHelpers.ConeCertificates.quadratic (pairForm B) r x hx
  simpa only [pair_apply] using checked

theorem cubic_certificate (A : I → I → I → ℝ) (r : J → I → ℝ) (x : I → ℝ)
    (hx : FleetHelpers.ConeCertificates.generated r x)
    (checked : ∀ a b c, 0 ≤ ∑ i, ∑ j, ∑ k, A i j k*r a i*r b j*r c k) :
    0 ≤ ∑ i, ∑ j, ∑ k, A i j k*x i*x j*x k := by
  rw [← cubic_apply]
  apply FleetHelpers.ConeCertificates.cubic (cubicForm A) r x hx
  simpa only [cubic_apply] using checked

end FleetHelpers.TemplateForms
