import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod

namespace TableauFleet

private theorem tagRectCard {α T : Type*} [Fintype T] (a : Finset α) :
    (a.product (Finset.univ : Finset T)).card = a.card * Fintype.card T :=
  (Finset.card_product a (Finset.univ : Finset T)).trans (by rw [Finset.card_univ])

/-- Cancel a finite tag from a bijection while keeping each chosen output on an
edge traversed by the original bijection. -/
theorem cancelTag {X Y T : Type*} [Finite X] [Finite Y] [Finite T] [Nonempty T]
    (e : X × T ≃ Y × T) : ∃ σ : X ≃ Y, ∀ x, ∃ t : T, (e (x,t)).1 = σ x := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  let _ : Fintype T := Fintype.ofFinite T
  let neighbors : X → Finset Y := fun x =>
    Finset.univ.image (fun t : T => (e (x,t)).1)
  have positive : 0 < Fintype.card T := Fintype.card_pos
  have hall : ∀ s : Finset X, s.card ≤ (s.biUnion neighbors).card := by
    intro s
    have contained : (s.product (Finset.univ : Finset T)).map e.toEmbedding ⊆
        (s.biUnion neighbors).product (Finset.univ : Finset T) := by
      intro z hz
      obtain ⟨⟨x,t⟩, hxt, rfl⟩ := Finset.mem_map.mp hz
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_biUnion.mpr ⟨x, (Finset.mem_product.mp hxt).1, ?_⟩, Finset.mem_univ _⟩
      exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
    have counted : s.card * Fintype.card T ≤ (s.biUnion neighbors).card * Fintype.card T := by
      have h := Finset.card_le_card contained
      rw [Finset.card_map, tagRectCard (T := T) s, tagRectCard (T := T) (s.biUnion neighbors)] at h
      exact h
    by_contra h
    exact (Nat.not_lt_of_le counted) (Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge h) positive)
  obtain ⟨f, hf, edges⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' neighbors).mp hall
  have same : Fintype.card X * Fintype.card T = Fintype.card Y * Fintype.card T := by
    simpa only [Fintype.card_prod] using Fintype.card_congr e
  have onto : Function.Surjective f := by
    by_contra h
    exact (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_right
      (Fintype.card_lt_of_injective_not_surjective f hf h) positive)) same
  refine ⟨Equiv.ofBijective f ⟨hf, onto⟩, ?_⟩
  intro x
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp (edges x)
  exact ⟨t, ht⟩

end TableauFleet
