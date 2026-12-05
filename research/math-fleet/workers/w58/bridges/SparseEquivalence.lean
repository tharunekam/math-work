import AlternatingLayers
import CofinalSparse

/-!
# Equivalent formulation using near-maximal graphs with few empty faces

The two alternating covers furnish a square-free graph of density at least
one half in every positive dimension. If the conjecture holds, this graph
already comes within any fixed positive density of each square-free graph.
-/

open SimpleGraph Filter

namespace MathFleet.W58.EmptySquare

theorem sparse_near_maximizers_of_root (root : type_of% @Erdos86.erdos_86) :
    SparseNearMaximizers := by
  intro η hη
  filter_upwards [root η hη, eventually_ge_atTop 1] with n hcap hn
  obtain ⟨M, hM, hfree, hempty, hhalf⟩ :=
    MathFleet.W58.AlternatingLayers.exists_half_meeting_every_square n
  refine ⟨M, hM, hfree, ?_, ?_⟩
  · rw [hempty, Nat.cast_zero]
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    positivity
  · intro H hH hf
    have hlt : (H.edgeSet.ncard : ℝ) < (1 / 2 + η) * n * 2 ^ (n - 1 : ℕ) :=
      lt_of_not_ge (fun he => hf (hcap H hH he))
    have hreal : (n : ℝ) * (2 : ℝ) ^ n ≤ 4 * (M.edgeSet.ncard : ℝ) := by
      exact_mod_cast hhalf
    have hn1 : n - 1 + 1 = n := by omega
    have hp : (2 : ℝ) ^ n = 2 ^ (n - 1) * 2 := by
      conv_lhs => rw [← hn1]
      rw [pow_succ]
    rw [hp] at hreal
    linarith only [hlt, hreal]

theorem root_iff_sparse_near_maximizers :
    (type_of% @Erdos86.erdos_86) ↔ SparseNearMaximizers :=
  ⟨sparse_near_maximizers_of_root, root_of_sparse_near_maximizers⟩

theorem root_iff_cofinal_sparse_witnesses :
    (type_of% @Erdos86.erdos_86) ↔ CofinalSparseWitnesses := by
  refine ⟨?_, root_of_cofinal_sparse_witnesses⟩
  intro root η hη
  exact (sparse_near_maximizers_of_root root η hη).frequently

end MathFleet.W58.EmptySquare

#print axioms MathFleet.W58.EmptySquare.root_iff_sparse_near_maximizers

#print axioms MathFleet.W58.EmptySquare.root_iff_cofinal_sparse_witnesses
