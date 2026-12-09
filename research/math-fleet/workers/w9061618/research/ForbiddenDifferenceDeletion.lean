import SeparatedDifferenceGluing
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-! Deleting the upper endpoints of forbidden differences in a finite Sidon block. -/

namespace DenseSidon.Blocks

open DenseSidon.Greedy

/-- Delete at most one upper endpoint for each forbidden positive difference.
Distinct forbidden differences may choose the same endpoint. -/
theorem prune_forbidden_differences (Q D : Finset ℕ) (hs : Sidon (fun x => x ∈ Q)) :
    ∃ R : Finset ℕ, R ⊆ Q ∧ Q.card ≤ R.card + D.card ∧ Sidon (fun x => x ∈ R) ∧
      ∀ t ∈ D, ¬positiveDifference (fun x => x ∈ R) t := by
  classical
  let realized (t : ℕ) := ∃ b ∈ Q, ∃ a ∈ Q, a < b ∧ b-a = t
  let upper (t : ℕ) := if ht : realized t then Classical.choose ht else 0
  let bad := (D.filter realized).image upper
  let R := Q \ bad
  have sub : R ⊆ Q := by
    intro x hx
    exact (Finset.mem_sdiff.mp hx).1
  have small : bad.card ≤ D.card := by
    calc
      bad.card ≤ (D.filter realized).card := Finset.card_image_le
      _ ≤ D.card := Finset.card_le_card (Finset.filter_subset _ _)
  have chosen {t : ℕ} (ht : realized t) :
      upper t ∈ Q ∧ ∃ a ∈ Q, a < upper t ∧ upper t-a = t := by
    simpa only [upper, dif_pos ht] using (Classical.choose_spec ht)
  refine ⟨R, sub, ?_, ?_, ?_⟩
  · have cover : Q ⊆ R ∪ bad := by
      intro x hx
      by_cases removed : x ∈ bad
      · exact Finset.mem_union_right _ removed
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, removed⟩)
    exact (Finset.card_le_card cover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left small R.card))
  · intro a b c d ha hb hc hd
    exact hs a b c d (sub ha) (sub hb) (sub hc) (sub hd)
  · intro t ht hit
    obtain ⟨a, b, ha, hb, ab, delta⟩ := hit
    have occurs : realized t := ⟨b, sub hb, a, sub ha, ab, delta⟩
    have removed : upper t ∈ bad :=
      Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, occurs⟩, rfl⟩
    obtain ⟨hupper, u, hu, u_lt, u_delta⟩ := chosen occurs
    have same := (sidon_iff_unique_positive_differences _).mp hs a b u (upper t)
      (sub ha) (sub hb) hu hupper ab u_lt (delta.trans u_delta.symm)
    exact (Finset.mem_sdiff.mp hb).2 (same.2.symm ▸ removed)

/-- Positive differences of the finite block, counted without multiplicity. -/
def differenceSet (P : Finset ℕ) : Finset ℕ :=
  ((P.product P).filter (fun q => q.1 < q.2)).image (fun q => q.2-q.1)

theorem mem_differenceSet (P : Finset ℕ) (t : ℕ) :
    t ∈ differenceSet P ↔ positiveDifference (fun x => x ∈ P) t := by
  constructor
  · intro ht
    obtain ⟨q, hq, delta⟩ := Finset.mem_image.mp ht
    obtain ⟨pair, inc⟩ := Finset.mem_filter.mp hq
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp pair
    exact ⟨q.1, q.2, ha, hb, inc, delta⟩
  · rintro ⟨a, b, ha, hb, ab, delta⟩
    exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha,hb⟩, ab⟩, delta⟩

theorem differenceSet_card_le (P : Finset ℕ) : (differenceSet P).card ≤ P.card.choose 2 := by
  calc
    (differenceSet P).card ≤ ((P.product P).filter (fun q => q.1 < q.2)).card :=
      Finset.card_image_le
    _ = P.card.choose 2 := Finset.card_product_filter_lt (s := P)

/-- In a Sidon block every strictly ordered pair contributes a distinct difference. -/
theorem differenceSet_card_of_sidon (P : Finset ℕ) (hs : Sidon (fun z => z ∈ P)) :
    (differenceSet P).card = P.card.choose 2 := by
  let pairs := (P.product P).filter (fun q => q.1 < q.2)
  have inj : Set.InjOn (fun q : ℕ × ℕ => q.2-q.1) (pairs : Set (ℕ × ℕ)) := by
    intro x hx y hy eq
    obtain ⟨xpair, xlt⟩ := Finset.mem_filter.mp hx
    obtain ⟨ypair, ylt⟩ := Finset.mem_filter.mp hy
    obtain ⟨xa, xb⟩ := Finset.mem_product.mp xpair
    obtain ⟨ya, yb⟩ := Finset.mem_product.mp ypair
    have same := (sidon_iff_unique_positive_differences _).mp hs x.1 x.2 y.1 y.2
      xa xb ya yb xlt ylt eq
    exact Prod.ext same.1 same.2
  calc
    (differenceSet P).card = pairs.card := Finset.card_image_of_injOn inj
    _ = P.card.choose 2 := Finset.card_product_filter_lt (s := P)

/-- Within separated sum bands, any two finite Sidon blocks can be glued
after deleting at most the number of distinct positive differences of the lower block. -/
theorem glue_after_pruning_differences (P Q : Finset ℕ) {lo hi lo' hi' : ℕ}
    (ps : Sidon (fun x => x ∈ P)) (qs : Sidon (fun x => x ∈ Q))
    (old : ∀ a ∈ P, lo ≤ a ∧ a ≤ hi) (new : ∀ a ∈ Q, lo' ≤ a ∧ a ≤ hi')
    (firstGap : hi+hi < lo+lo') (secondGap : hi+hi' < lo'+lo') :
    ∃ R : Finset ℕ, R ⊆ Q ∧ Q.card ≤ R.card + P.card.choose 2 ∧
      Sidon (fun z => z ∈ P ∨ z ∈ R) := by
  obtain ⟨R, sub, keep, rs, avoid⟩ := prune_forbidden_differences Q (differenceSet P) qs
  rw [differenceSet_card_of_sidon P ps] at keep
  refine ⟨R, sub, keep, sidon_union_of_separated_sum_bands ps rs old
    (fun z hz => new z (sub hz)) firstGap secondGap ?_⟩
  intro t lower upper
  exact avoid t ((mem_differenceSet P t).mpr lower) upper

end DenseSidon.Blocks

#print axioms DenseSidon.Blocks.prune_forbidden_differences
#print axioms DenseSidon.Blocks.mem_differenceSet
#print axioms DenseSidon.Blocks.differenceSet_card_le
#print axioms DenseSidon.Blocks.differenceSet_card_of_sidon
#print axioms DenseSidon.Blocks.glue_after_pruning_differences
