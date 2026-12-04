import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Counting all possible red-neighbor assignments for a new vertex. These finite
covering lemmas contain no Ramsey convergence assumption.
-/

namespace Erdos77PatternCover

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

/-- Assignments containing all vertices of a prescribed red clique. -/
def redPatterns (U S : Finset V) : Finset (Finset V) :=
  (U \ S).powerset.image (fun A => S ∪ A)

/-- Assignments avoiding all vertices of a prescribed blue clique. -/
def bluePatterns (U S : Finset V) : Finset (Finset V) :=
  (U \ S).powerset

theorem mem_redPatterns_of_subset {U S A : Finset V}
    (hAU : A ⊆ U) (hSA : S ⊆ A) : A ∈ redPatterns U S := by
  apply Finset.mem_image.mpr
  refine ⟨A \ S, Finset.mem_powerset.mpr ?_, ?_⟩
  · intro v hv
    obtain ⟨hvA, hvS⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_sdiff.mpr ⟨hAU hvA, hvS⟩
  · exact Finset.union_sdiff_of_subset hSA

theorem mem_bluePatterns_of_disjoint {U S A : Finset V}
    (hAU : A ⊆ U) (hSA : Disjoint S A) : A ∈ bluePatterns U S := by
  apply Finset.mem_powerset.mpr
  intro v hv
  refine Finset.mem_sdiff.mpr ⟨hAU hv, ?_⟩
  intro hvS
  exact Finset.disjoint_left.mp hSA hvS hv

theorem card_redPatterns_le {U S : Finset V} (hSU : S ⊆ U) :
    (redPatterns U S).card ≤ 2 ^ (U.card - S.card) := by
  calc
    (redPatterns U S).card ≤ (U \ S).powerset.card := Finset.card_image_le
    _ = 2 ^ (U.card - S.card) := by
      rw [Finset.card_powerset, Finset.card_sdiff_of_subset hSU]

theorem card_bluePatterns {U S : Finset V} (hSU : S ⊆ U) :
    (bluePatterns U S).card = 2 ^ (U.card - S.card) := by
  rw [bluePatterns, Finset.card_powerset, Finset.card_sdiff_of_subset hSU]

/-- If uniform forbidden red and blue sets block every new-vertex assignment,
their combined number is at least `2^n`. The two families need not be disjoint. -/
theorem pow_le_card_add_card_of_cover (U : Finset V) (F H : Finset (Finset V))
    (n : ℕ) (hF : ∀ S ∈ F, S ⊆ U ∧ S.card = n)
    (hH : ∀ T ∈ H, T ⊆ U ∧ T.card = n)
    (hcover : ∀ A ⊆ U, (∃ S ∈ F, S ⊆ A) ∨ (∃ T ∈ H, Disjoint T A)) :
    2 ^ n ≤ F.card + H.card := by
  have hn : n ≤ U.card := by
    rcases hcover ∅ (Finset.empty_subset U) with ⟨S, hS, _⟩ | ⟨T, hT, _⟩
    · rw [← (hF S hS).2]
      exact Finset.card_le_card (hF S hS).1
    · rw [← (hH T hT).2]
      exact Finset.card_le_card (hH T hT).1
  have hsub : U.powerset ⊆ F.biUnion (redPatterns U) ∪ H.biUnion (bluePatterns U) := by
    intro A hA
    have hAU := Finset.mem_powerset.mp hA
    rcases hcover A hAU with ⟨S, hS, hSA⟩ | ⟨T, hT, hTA⟩
    · exact Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨S, hS, mem_redPatterns_of_subset hAU hSA⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨T, hT, mem_bluePatterns_of_disjoint hAU hTA⟩)
  have hred : (F.biUnion (redPatterns U)).card ≤ F.card * 2 ^ (U.card - n) := by
    calc
      (F.biUnion (redPatterns U)).card ≤ ∑ S ∈ F, (redPatterns U S).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ S ∈ F, 2 ^ (U.card - n) := by
        apply Finset.sum_le_sum
        intro S hS
        simpa only [(hF S hS).2] using card_redPatterns_le (hF S hS).1
      _ = F.card * 2 ^ (U.card - n) := by simp
  have hblue : (H.biUnion (bluePatterns U)).card ≤ H.card * 2 ^ (U.card - n) := by
    calc
      (H.biUnion (bluePatterns U)).card ≤ ∑ T ∈ H, (bluePatterns U T).card :=
        Finset.card_biUnion_le
      _ = H.card * 2 ^ (U.card - n) := by
        apply Finset.sum_const_nat
        intro T hT
        simpa only [(hH T hT).2] using card_bluePatterns (hH T hT).1
  have hcount : 2 ^ U.card ≤ (F.card + H.card) * 2 ^ (U.card - n) := by
    calc
      2 ^ U.card = U.powerset.card := (Finset.card_powerset U).symm
      _ ≤ (F.biUnion (redPatterns U) ∪ H.biUnion (bluePatterns U)).card :=
        Finset.card_le_card hsub
      _ ≤ (F.biUnion (redPatterns U)).card + (H.biUnion (bluePatterns U)).card :=
        Finset.card_union_le _ _
      _ ≤ F.card * 2 ^ (U.card - n) + H.card * 2 ^ (U.card - n) :=
        Nat.add_le_add hred hblue
      _ = (F.card + H.card) * 2 ^ (U.card - n) := (Nat.add_mul _ _ _).symm
  have hpower : 2 ^ n * 2 ^ (U.card - n) = 2 ^ U.card := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hn]
  have hcount' : 2 ^ n * 2 ^ (U.card - n) ≤
      (F.card + H.card) * 2 ^ (U.card - n) := by
    rw [hpower]
    exact hcount
  have hpos : 0 < 2 ^ (U.card - n) := Nat.pow_pos (by decide)
  exact Nat.le_of_mul_le_mul_right hcount' hpos

end Erdos77PatternCover

#print axioms Erdos77PatternCover.pow_le_card_add_card_of_cover
