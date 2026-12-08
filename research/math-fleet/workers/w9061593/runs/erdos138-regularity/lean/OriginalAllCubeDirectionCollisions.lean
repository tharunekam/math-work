import OriginalDistinctCubeCornerCollision
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset
open scoped BigOperators Classical

namespace E138Regularity.GowersIndicatorTransfer

/-- Global collision bound for the original subset-indexed cube directions. Every bad tuple is
covered by a kernel of one genuine nonzero signed corner difference. -/
theorem all_original_colliding_direction_count {I G : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup G] [Fintype G] [DecidableEq G] :
    Fintype.card G * (Finset.univ.filter (fun h : I → G =>
      ¬ Function.Injective (fun J : Finset I => ∑ i ∈ J, h i))).card ≤
      (Fintype.card (Finset I))^2 * Fintype.card (I → G) := by
  classical
  let directions := Finset.univ.filter (fun h : I → G =>
    ¬ Function.Injective (fun J : Finset I => ∑ i ∈ J, h i))
  let pair (jk : Finset I × Finset I) : Finset (I → G) :=
    if jk.1 = jk.2 then ∅ else (((cornerDifference (G := G) jk.1 jk.2).ker : Set (I → G))).toFinset
  have cover : directions ⊆ Finset.univ.biUnion pair := by
    intro h hh
    by_contra missing
    apply (Finset.mem_filter.mp hh).2
    intro J K same
    by_contra ne
    apply missing
    refine Finset.mem_biUnion.mpr ⟨(J,K),Finset.mem_univ _,?_⟩
    simp only [pair,if_neg ne,Set.mem_toFinset]
    change (∑ i ∈ J, h i) - (∑ i ∈ K, h i) = 0
    exact sub_eq_zero.mpr same
  have each (jk : Finset I × Finset I) :
      Fintype.card G * (pair jk).card ≤ Fintype.card (I → G) := by
    by_cases eq : jk.1 = jk.2
    · simp [pair,eq]
    · rw [show pair jk = _ from if_neg eq, Set.toFinset_card]
      have exactSize := true_two_corner_collision_count (G := G) jk.1 jk.2 eq
      simpa only [Nat.card_eq_fintype_card] using exactSize.ge
  have unionBound : directions.card ≤ ∑ jk, (pair jk).card :=
    (Finset.card_le_card cover).trans Finset.card_biUnion_le
  change Fintype.card G * directions.card ≤ _
  calc
    _ ≤ Fintype.card G * ∑ jk, (pair jk).card := Nat.mul_le_mul_left _ unionBound
    _ = ∑ jk, Fintype.card G * (pair jk).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _jk : Finset I × Finset I, Fintype.card (I → G) := Finset.sum_le_sum fun jk _ => each jk
    _ = _ := by simp [Fintype.card_prod,pow_two]

end E138Regularity.GowersIndicatorTransfer
