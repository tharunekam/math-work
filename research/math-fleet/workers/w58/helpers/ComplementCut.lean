import Mathlib

/-!
# Internal edge counts on complementary sides of a cube cut

In a transverse coordinate direction, flipping the bit permutes all sites.
Count orientations of edges inside the set of retained crossing sites and
inside its complement. Their difference is determined by the number of sites
on each side. All counts below use both orientations.
-/

open scoped BigOperators Classical

namespace W58.Erdos86

theorem permutation_cut_balance {V : Type*} [Fintype V] (S : Finset V) (σ : V ≃ V) :
    (S ∩ S.map σ.toEmbedding).card + Fintype.card V =
      2 * S.card + ((S ∪ S.map σ.toEmbedding)ᶜ).card := by
  classical
  have hu := Finset.card_union_add_card_inter S (S.map σ.toEmbedding)
  have hmax := Finset.card_le_univ (S ∪ S.map σ.toEmbedding)
  simp only [Finset.card_map] at hu
  rw [Finset.card_compl]
  omega

theorem matching_family_cut_balance {V I : Type*} [Fintype V] (S : Finset V)
    (directions : Finset I) (flip : I → V ≃ V) :
    (∑ i ∈ directions, (S ∩ S.map (flip i).toEmbedding).card) +
      directions.card * Fintype.card V =
    directions.card * (2 * S.card) +
      ∑ i ∈ directions, ((S ∪ S.map (flip i).toEmbedding)ᶜ).card := by
  classical
  calc
    _ = ∑ i ∈ directions, ((S ∩ S.map (flip i).toEmbedding).card + Fintype.card V) := by
      simp [Finset.sum_add_distrib]
    _ = ∑ i ∈ directions, (2 * S.card + ((S ∪ S.map (flip i).toEmbedding)ᶜ).card) := by
      exact Finset.sum_congr rfl (fun i _ => permutation_cut_balance S (flip i))
    _ = _ := by simp [Finset.sum_add_distrib]

#print axioms permutation_cut_balance
#print axioms matching_family_cut_balance

end W58.Erdos86
