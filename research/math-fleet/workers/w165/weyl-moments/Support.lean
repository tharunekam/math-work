import FormalConjectures.OpenQuantumProblems.«35»

open OpenQuantumProblem35
open scoped BigOperators
noncomputable section

namespace WeylMoment

/-- Summing the weighted moments against a conjugate character isolates one coefficient. -/
theorem invert_moments {B X : Type*} [Fintype B] [Fintype X] [DecidableEq X]
    (χ : B → X → ℂ) (D : ℂ)
    (orth : ∀ x y, (∑ b, χ b x * star (χ b y)) = if x = y then D else 0)
    (f : X → ℂ) (y : X) :
    (∑ b, (∑ x, χ b x * f x) * star (χ b y)) = D * f y := by
  classical
  calc
    _ = ∑ b, ∑ x, (χ b x * star (χ b y)) * f x := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = ∑ x, (∑ b, χ b x * star (χ b y)) * f x := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ = D * f y := by simp [orth, ite_mul]

/-- The trivial Weyl expectation is the squared Hilbert norm. -/
theorem total_mass {n d : ℕ} (ψ : StateVector n d) (hψ : IsNormalized ψ) :
    (∑ x : Config n d, star (ψ x) * ψ x) = 1 := by
  have mass : (∑ x : Config n d, ‖ψ x‖ ^ 2) = 1 := by
    simpa only [EuclideanSpace.norm_sq_eq] using (isNormalized_iff_norm_sq_eq_one ψ).mp hψ
  calc
    _ = ∑ x : Config n d, ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [Complex.star_def, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    _ = 1 := by exact_mod_cast mass

end WeylMoment
