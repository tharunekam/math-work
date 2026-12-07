import Mathlib

namespace FleetHelpers.WeakSignatureRank

theorem strict_kernel_injective {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (F : V →ₗ[ℝ] W) (Q : V → ℝ)
    (strict : ∀ v, F v = 0 → v ≠ 0 → 0 < Q v)
    (nonpositive : ∀ v, Q v ≤ 0) : Function.Injective F := by
  intro a b hab
  by_contra h
  have hk : F (a-b) = 0 := by rw [map_sub,hab,sub_self]
  exact (not_lt_of_ge (nonpositive (a-b))) (strict (a-b) hk (sub_ne_zero.mpr h))

theorem flat_second_variation (s l q e : ℝ) :
    (s+e*l+8*e^2*q)+(s-e*l+8*e^2*q)-2*s=16*e^2*q := by ring

theorem opposite_pair_weights {a b c d e f : ℝ}
    (h : 0 < a+b-c-d-e-f) : c+d+e+f < a+b := by linarith

theorem overflow_count {overA overB weakA weakB coverA coverB : ℕ}
    (hA : overA+weakA ≤ coverA+weakB) (hB : overB+weakB ≤ coverB+weakA) :
    overA+overB ≤ coverA+coverB := by omega

theorem fractional_split (a b q r : ℝ) :
    (a-q)*(b-r)+q*(b-r)+(a-q)*r+q*r=a*b := by ring

end FleetHelpers.WeakSignatureRank
