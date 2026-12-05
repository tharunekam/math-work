import W390NineBridge
import W390NineCertificateSmall
import W390NineCertificateTail
import W390CubicDistance
import W390UnequalAttainment

/-! The exact edit minimum of the unequal blowup for every heavy scale at least the light scale. -/

namespace W390NineOptimum

open W390AnchoredWitness W390WeightedBoundary W390NineCertificate W390NineBridge
open W390UnequalAttainment W390UnequalWeights W390Representatives W390Clone

theorem base_lower (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3)
    (hc : W390Structure.Clean H) (q M : ℕ) (hq : 0 < q) (hM : q ≤ M) :
    polynomial q M ≤ layers H q M := by
  have ok := feasible H hH hc
  have h₁ := unit_cost (flipIndices H) ok
  have h₂ := derivative_at_one (flipIndices H) ok
  have h₃ := mixed_at_two (flipIndices H) ok
  have h₄ := quadratic_tail (flipIndices H) ok
  have h₅ := linear_tail (flipIndices H) ok
  rw [weight_layers 1 1 1 1 H hH] at h₁
  rw [weight_layers 3 2 1 0 H hH] at h₂
  rw [weight_layers 12 8 5 3 H hH] at h₃
  rw [weight_layers 4 1 0 0 H hH] at h₄
  rw [weight_layers 4 2 1 0 H hH] at h₅
  have inner := inner_minimum H hH hc
  have n₁ : 122974560+353551860+420681960 ≤
      layerCost H 3 + layerCost H 2 + layerCost H 1 + layerCost H 0 := by omega
  have n₂ : 2*122974560+353551860 ≤
      3*layerCost H 3 + 2*layerCost H 2 + layerCost H 1 := by omega
  have n₃ : 8*122974560+5*353551860+3*420681960 ≤
      12*layerCost H 3 + 8*layerCost H 2 + 5*layerCost H 1 + 3*layerCost H 0 := by omega
  have n₄ : 122974560 ≤ 4*layerCost H 3 + layerCost H 2 := by omega
  have n₅ : 2*122974560+353551860 ≤ 4*layerCost H 3 + 2*layerCost H 2 + layerCost H 1 := by omega
  have realBound := W390CubicDistance.homogeneous
    (layerCost H 3 : ℝ) (layerCost H 2 : ℝ) (layerCost H 1 : ℝ) (layerCost H 0 : ℝ)
    122974560 353551860 420681960 (q : ℝ) (M : ℝ) (by positivity)
    (by exact_mod_cast hq) (by exact_mod_cast hM) (by exact_mod_cast inner)
    (by exact_mod_cast n₁) (by exact_mod_cast n₂) (by exact_mod_cast n₃)
    (by exact_mod_cast n₄) (by exact_mod_cast n₅)
  have naturalBound :
      122974560*q*M^2 + 353551860*q^2*M + 420681960*q^3 ≤
      layerCost H 3*M^3 + layerCost H 2*q*M^2 + layerCost H 1*q^2*M + layerCost H 0*q^3 := by
    exact_mod_cast realBound
  simpa only [polynomial, layers, Nat.mul_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
    using naturalBound

theorem optimum {V : Type*} [Fintype V] [DecidableEq V] (color : V → Vertex) (q M : ℕ)
    (hq : 0 < q) (hM : q ≤ M)
    (sizes : ∀ i, Fintype.card (Fiber color i) = classSize baseSize heavy q M i) :
    IsLeast {n : ℕ | ∃ H : Finset (Finset V), H ⊆ Finset.univ.powersetCard 3 ∧
      W390Structure.Clean H ∧ n = (pull color witness \ H).card + (H \ pull color witness).card}
      (polynomial q M) :=
  optimum_of_base_lower color q M hq (lt_of_lt_of_le hq hM) sizes
    (fun H hH hc => base_lower H hH hc q M hq hM)

end W390NineOptimum
