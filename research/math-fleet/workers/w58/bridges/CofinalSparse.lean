import EmptySquare
import CofinalDimensions

/-!
# Sparse near-maximizers along unbounded dimensions suffice

A finite density bound propagates upward by the pinned R1 facet averaging
theorem. The witnesses for distinct precisions may occur at different dimensions.
-/

open Filter SimpleGraph

namespace MathFleet.W58.EmptySquare

def CofinalSparseWitnesses : Prop :=
  ∀ η : ℝ, 0 < η → ∃ᶠ n : ℕ in atTop, SparseNearWitness η n

theorem root_of_cofinal_sparse_witnesses (witnesses : CofinalSparseWitnesses) :
    type_of% @Erdos86.erdos_86 := by
  apply MathFleet.W58.CofinalDimensions.root_of_one_dimension
  intro δ hδ
  have hη : 0 < δ / 2 := by positivity
  obtain ⟨b, hb⟩ := eventually_atTop.mp (dense_forces_many_empty (δ / 2) hη)
  obtain ⟨m, hm, hnear⟩ := frequently_atTop.mp (witnesses (δ / 2) hη) (max b 1)
  have hmb : b ≤ m := (le_max_left _ _).trans hm
  have hm1 : 1 ≤ m := (le_max_right _ _).trans hm
  refine ⟨m, hm1, ?_⟩
  intro H hH hf
  obtain ⟨M, hM, hfree, hsparse, hdom⟩ := hnear
  have hlow : (M.edgeSet.ncard : ℝ) < (1 / 2 + δ / 2) * m * 2 ^ (m - 1 : ℕ) :=
    lt_of_not_ge (fun hsize => (not_lt_of_ge (hb m hmb M hM hsize hfree)) hsparse)
  have hdist := hdom H hH hf
  have hm' : m - 1 + 1 = m := by omega
  have hpow : (2 : ℝ) ^ m = 2 ^ (m - 1) * 2 := by
    conv_lhs => rw [← hm']
    rw [pow_succ]
  rw [hpow]
  linarith only [hlow, hdist]

end MathFleet.W58.EmptySquare

#print axioms MathFleet.W58.EmptySquare.root_of_cofinal_sparse_witnesses
