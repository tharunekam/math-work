import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.Ring.Parity

namespace Erdos552

/-- A linear square root of a nonsquare scalar can exist only in even dimension. -/
theorem even_finrank_of_comp_self_eq_nonsquare_smul_id
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : V →ₗ[K] V) {a : K} (ha : ¬ IsSquare a)
    (hT : T.comp T = a • LinearMap.id) : Even (Module.finrank K V) := by
  have hdet : LinearMap.det T * LinearMap.det T = a ^ Module.finrank K V := by
    simpa only [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one] using
      congrArg (fun f : V →ₗ[K] V => LinearMap.det f) hT
  rcases Nat.even_or_odd (Module.finrank K V) with heven | ⟨k, hk⟩
  · exact heven
  · exfalso
    apply ha
    have ha0 : a ≠ 0 := by
      intro h
      exact ha ⟨0, by simp [h]⟩
    have hk0 : a ^ k ≠ 0 := pow_ne_zero k ha0
    have hdim : Module.finrank K V = k + k + 1 := by simpa only [two_mul] using hk
    refine ⟨LinearMap.det T / a ^ k, ?_⟩
    rw [div_mul_div_comm]
    apply (eq_div_iff_mul_eq (mul_ne_zero hk0 hk0)).2
    calc
      a * (a ^ k * a ^ k) = a ^ (k + k + 1) := by rw [pow_succ, pow_add, mul_comm]
      _ = a ^ Module.finrank K V := by rw [hdim]
      _ = LinearMap.det T * LinearMap.det T := hdet.symm

/-- The scalar square identity need only hold on the invariant subspace. -/
theorem even_finrank_invariant_of_sq_eq_nonsquare_smul
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (W : Submodule K V) [FiniteDimensional K W] (T : V →ₗ[K] V)
    (hW : ∀ x ∈ W, T x ∈ W) {a : K} (ha : ¬ IsSquare a)
    (hT : ∀ x ∈ W, T (T x) = a • x) : Even (Module.finrank K W) := by
  apply even_finrank_of_comp_self_eq_nonsquare_smul_id (T.restrict hW) ha
  apply LinearMap.ext
  intro x
  exact Subtype.ext (hT x x.property)

end Erdos552

#print axioms Erdos552.even_finrank_of_comp_self_eq_nonsquare_smul_id
#print axioms Erdos552.even_finrank_invariant_of_sq_eq_nonsquare_smul
