import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Erdos165.CutExpansion

variable {V : Type*} [DecidableEq V]

def Independent (E : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ E u v

/-- The deletion comparison is stated with a rank upper bound b on the
remaining graph. For an increasing f this follows from the comparison with
its exact independence number. A and X need not be disjoint for this lemma. -/
theorem deletion_bound_of_anticomplete (E : V → V → Prop)
    (symm : ∀ u v, E u v → E v u) (f : ℕ → ℝ)
    {W A X I : Finset V} {a : ℕ}
    (hA : A ⊆ W) (hX : X ⊆ W) (hI : I ⊆ A)
    (hi : Independent E I)
    (hcross : ∀ u ∈ A, ∀ v ∈ W \ (A ∪ X), ¬ E u v)
    (hmax : ∀ J ⊆ W, Independent E J → J.card ≤ a)
    (hcrit : ∀ D ⊆ W, ∀ b : ℕ,
      (∀ J ⊆ W \ D, Independent E J → J.card ≤ b) →
      f a ≤ (D.card : ℝ) + f b) :
    f a - f (a - I.card) ≤ (A.card : ℝ) + (X.card : ℝ) := by
  classical
  have hD : A ∪ X ⊆ W := Finset.union_subset hA hX
  have hcap : ∀ J ⊆ W \ (A ∪ X), Independent E J → J.card ≤ a - I.card := by
    intro J hJ hj
    have hd : Disjoint I J := by
      rw [Finset.disjoint_left]
      intro u hu huv
      exact (Finset.mem_sdiff.mp (hJ huv)).2 (Finset.mem_union.mpr (Or.inl (hI hu)))
    have hsub : I ∪ J ⊆ W := Finset.union_subset (hI.trans hA)
      (hJ.trans Finset.sdiff_subset)
    have hind : Independent E (I ∪ J) := by
      intro u hu v hv
      rcases Finset.mem_union.mp hu with hu | hu <;>
        rcases Finset.mem_union.mp hv with hv | hv
      · exact hi u hu v hv
      · exact hcross u (hI hu) v (hJ hv)
      · intro huv
        exact hcross v (hI hv) u (hJ hu) (symm u v huv)
      · exact hj u hu v hv
    have hbound := hmax _ hsub hind
    rw [Finset.card_union_of_disjoint hd] at hbound
    omega
  have h := hcrit (A ∪ X) hD (a - I.card) hcap
  have hcard : ((A ∪ X).card : ℝ) ≤ (A.card : ℝ) + (X.card : ℝ) := by
    have hnat : (A ∪ X).card ≤ A.card + X.card := by
      have h := Finset.card_union_add_card_inter A X
      omega
    exact_mod_cast hnat
  linarith

/-- A cut cover of cardinality m leaves at least q-m vertices on both sides,
where q is the smaller original side order. -/
theorem cut_cover_deficit {A B X : Finset V} :
    min A.card B.card ≤ X.card + min (A \ X).card (B \ X).card := by
  have hA : A.card ≤ X.card + (A \ X).card := by
    have h := Finset.card_sdiff_add_card_inter A X
    have hsub : A ∩ X ⊆ X := by
      intro v hv
      exact (Finset.mem_inter.mp hv).2
    have hle := Finset.card_le_card hsub
    omega
  have hB : B.card ≤ X.card + (B \ X).card := by
    have h := Finset.card_sdiff_add_card_inter B X
    have hsub : B ∩ X ⊆ X := by
      intro v hv
      exact (Finset.mem_inter.mp hv).2
    have hle := Finset.card_le_card hsub
    omega
  rcases le_total (A \ X).card (B \ X).card with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans hA
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans hB

end Erdos165.CutExpansion

#print axioms Erdos165.CutExpansion.deletion_bound_of_anticomplete
#print axioms Erdos165.CutExpansion.cut_cover_deficit
