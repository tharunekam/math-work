import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Data.Finset.Prod

namespace Erdos39

private def increasingPairs (B : Finset ℕ) : Finset (ℕ × ℕ) :=
  (B ×ˢ B).filter (fun p => p.1 < p.2)

private theorem mem_increasingPairs {B : Finset ℕ} {a b : ℕ}
    (ha : a ∈ B) (hb : b ∈ B) (hab : a < b) : (a, b) ∈ increasingPairs B :=
  Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩

/-- A candidate set exceeding the four explicit exclusion counts contains
a point extending the Sidon set and preserving all forbidden differences. -/
theorem greedy_extension_card (B D Q : Finset ℕ) (hB : IsSidon (B : Set ℕ))
    (havoid : ∀ a ∈ B, ∀ b ∈ B, a < b → b - a ∉ D)
    (hQ : B.card + 2 * (B.card * (D.card + B.card.choose 2)) +
      B.card.choose 2 < Q.card) :
    ∃ x ∈ Q, x ∉ B ∧ IsSidon ((B : Set ℕ) ∪ {x}) ∧
      ∀ a ∈ insert x B, ∀ b ∈ insert x B, a < b → b - a ∉ D := by
  classical
  let gaps := (increasingPairs B).image (fun t => t.2 - t.1)
  let F := D ∪ gaps
  let P := (B ×ˢ F).image (fun t : ℕ × ℕ => t.1 + t.2)
  let S := (B ×ˢ F).image (fun t : ℕ × ℕ => t.1 - t.2)
  let T := (increasingPairs B).image (fun t => (t.1 + t.2) / 2)
  have hg : gaps.card ≤ B.card.choose 2 := by
    calc
      gaps.card ≤ (increasingPairs B).card := Finset.card_image_le
      _ = _ := Finset.card_product_filter_lt (s := B)
  have ht : T.card ≤ B.card.choose 2 := by
    calc
      T.card ≤ (increasingPairs B).card := Finset.card_image_le
      _ = _ := Finset.card_product_filter_lt (s := B)
  have hf : F.card ≤ D.card + B.card.choose 2 :=
    (Finset.card_union_le D gaps).trans (Nat.add_le_add_left hg _)
  have hp : P.card ≤ B.card * (D.card + B.card.choose 2) := by
    calc
      P.card ≤ (B ×ˢ F).card := Finset.card_image_le
      _ = B.card * F.card := Finset.card_product _ _
      _ ≤ _ := Nat.mul_le_mul_left _ hf
  have hs : S.card ≤ B.card * (D.card + B.card.choose 2) := by
    calc
      S.card ≤ (B ×ˢ F).card := Finset.card_image_le
      _ = B.card * F.card := Finset.card_product _ _
      _ ≤ _ := Nat.mul_le_mul_left _ hf
  have hlen : (B ∪ (P ∪ (S ∪ T))).card < Q.card := by
    have h1 := Finset.card_union_le B (P ∪ (S ∪ T))
    have h2 := Finset.card_union_le P (S ∪ T)
    have h3 := Finset.card_union_le S T
    omega
  obtain ⟨x, hx, hxout⟩ := Finset.exists_mem_notMem_of_card_lt_card hlen
  have hout : x ∉ B ∧ x ∉ P ∧ x ∉ S ∧ x ∉ T := by
    simpa only [Finset.mem_union, not_or] using hxout
  have plus_ne (b : ℕ) (hb : b ∈ B) (d : ℕ) (hd : d ∈ F) : x ≠ b + d := by
    intro he
    exact hout.2.1 (Finset.mem_image.mpr ⟨(b, d), Finset.mem_product.mpr ⟨hb, hd⟩, he.symm⟩)
  have minus_ne (b : ℕ) (hb : b ∈ B) (d : ℕ) (hd : d ∈ F) : x ≠ b - d := by
    intro he
    exact hout.2.2.1 (Finset.mem_image.mpr ⟨(b, d), Finset.mem_product.mpr ⟨hb, hd⟩, he.symm⟩)
  have oldGap {a b : ℕ} (ha : a ∈ B) (hb : b ∈ B) (hab : a < b) : b - a ∈ F :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, b), mem_increasingPairs ha hb hab, rfl⟩)
  refine ⟨x, hx, hout.1, ?_, ?_⟩
  · apply (Set.IsSidon.insert hB).2
    right
    intro a ha b hb
    constructor
    · intro he
      by_cases hab : a = b
      · have hxa : x = a := by omega
        exact hout.1 (hxa.symm ▸ ha)
      · apply hout.2.2.2
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · refine Finset.mem_image.mpr ⟨(a, b), mem_increasingPairs ha hb hlt, ?_⟩
          change (a + b) / 2 = x
          omega
        · refine Finset.mem_image.mpr ⟨(b, a), mem_increasingPairs hb ha hgt, ?_⟩
          change (b + a) / 2 = x
          omega
    · intro c hc he
      by_cases hxb : x = b
      · exact hout.1 (hxb.symm ▸ hb)
      · rcases lt_or_gt_of_ne hxb with hlt | hgt
        · exact minus_ne b hb (a - c) (oldGap hc ha (by omega)) (by omega)
        · exact plus_ne b hb (c - a) (oldGap ha hc (by omega)) (by omega)
  · intro a ha b hb hab hd
    rcases Finset.mem_insert.mp ha with hax | ha
    · subst a
      rcases Finset.mem_insert.mp hb with hbx | hb
      · subst b
        omega
      · exact minus_ne b hb (b - x) (Finset.mem_union_left _ hd) (by omega)
    · rcases Finset.mem_insert.mp hb with hbx | hb
      · subst b
        exact plus_ne a ha (x - a) (Finset.mem_union_left _ hd) (by omega)
      · exact havoid a ha b hb hab hd

end Erdos39
