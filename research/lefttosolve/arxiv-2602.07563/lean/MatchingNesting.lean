import MatchingExchange

noncomputable section

open Set
open scoped BigOperators
open WastlundMatchingExchange

namespace WastlundMatchingNesting

variable {I R : Type*}

def other (old new : I ↪ R) (b : Block old new) : I ↪ R := by
  classical
  refine ⟨fun c => if blockOf old new c = b then old c else new c, ?_⟩
  intro x y he
  by_cases hx : blockOf old new x = b <;> by_cases hy : blockOf old new y = b
  · exact old.injective (by simpa [hx,hy] using he)
  · have hm : old x = new y := by simpa [hx,hy] using he
    exact (hy ((shared_block old new hm).trans hx)).elim
  · have hm : new x = old y := by simpa [hx,hy] using he
    exact (hx ((shared_block old new hm.symm).trans hy)).elim
  · exact new.injective (by simpa [hx,hy] using he)

@[simp] theorem other_on (old new : I ↪ R) (b : Block old new) (c : I)
    (h : blockOf old new c = b) : other old new b c = old c := by
  classical
  change (if blockOf old new c = b then old c else new c) = old c
  exact if_pos h

@[simp] theorem other_off (old new : I ↪ R) (b : Block old new) (c : I)
    (h : blockOf old new c ≠ b) : other old new b c = new c := by
  classical
  change (if blockOf old new c = b then old c else new c) = new c
  exact if_neg h

theorem other_common (old new : I ↪ R) (b : Block old new) :
    range old ∩ range new ⊆ range (other old new b) := by
  classical
  rintro _ ⟨⟨c, rfl⟩, ⟨d, hd⟩⟩
  have hcd := shared_block old new hd.symm
  by_cases hc : blockOf old new c = b
  · exact ⟨c, by simp [ hc]⟩
  · have hd' : blockOf old new d ≠ b := fun h => hc (hcd.symm.trans h)
    exact ⟨d, by simpa [ hd'] using hd⟩

theorem conserve [Fintype I] (old new : I ↪ R) (b : Block old new) (w : I → R → ℝ) :
    ∑ c, w c (WastlundMatchingExchange.flip old new b c) + ∑ c, w c (other old new b c) =
      ∑ c, w c (old c) + ∑ c, w c (new c) := by
  classical
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : blockOf old new c = b <;> simp [h, add_comm]

theorem one_lost [Fintype I] (old new : I ↪ R) (b : Block old new) {a c : I}
    (ha : old a ∉ range (WastlundMatchingExchange.flip old new b)) (hc : old c ∉ range (WastlundMatchingExchange.flip old new b)) : a = c := by
  classical
  let A := Finset.univ.map old
  let B := Finset.univ.map (WastlundMatchingExchange.flip old new b)
  have hA (y : R) : y ∈ A ↔ y ∈ range old := by simp [A, Set.mem_range]
  have hB (y : R) : y ∈ B ↔ y ∈ range (WastlundMatchingExchange.flip old new b) := by simp [B, Set.mem_range]
  have hcard : A.card = B.card := by simp [A, B]
  have hgain : (B \ A).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨x', rfl⟩ := (hB x).mp (Finset.mem_sdiff.mp hx).1
    obtain ⟨y', rfl⟩ := (hB y).mp (Finset.mem_sdiff.mp hy).1
    have e := flip_one_new old new b
      (fun h => (Finset.mem_sdiff.mp hx).2 ((hA _).mpr h))
      (fun h => (Finset.mem_sdiff.mp hy).2 ((hA _).mpr h))
    exact congrArg (WastlundMatchingExchange.flip old new b) e
  have hloss : (A \ B).card ≤ 1 := (Finset.card_sdiff_comm hcard).le.trans hgain
  have hmem (x : I) (h : old x ∉ range (WastlundMatchingExchange.flip old new b)) : old x ∈ A \ B :=
    Finset.mem_sdiff.mpr ⟨(hA _).mpr ⟨x,rfl⟩, fun h' => h ((hB _).mp h')⟩
  exact old.injective (Finset.card_le_one.mp hloss _ (hmem a ha) _ (hmem c hc))

theorem dropped (old new : I ↪ R) {a : I} (h : old a ∉ range new) :
    old a ∉ range (WastlundMatchingExchange.flip old new (blockOf old new a)) := by
  classical
  rintro ⟨c, hc⟩
  by_cases e : blockOf old new c = blockOf old new a
  · exact h ⟨c, by simpa [e] using hc⟩
  · have q : c = a := old.injective (by simpa [e] using hc)
    exact e (congrArg (blockOf old new) q)

/-- Dummy-completed assignment nesting. The old allocation uses the private
dummy at the forbidden column. The new allocation omits that dummy. A common
collection of mandatory rows encodes the remaining padding rows. -/
theorem nested [Fintype I] (old new : I ↪ R) (w : I → R → ℝ) (mandatory : Set R)
    (x0 : I) (privateRow : R) (h0 : old x0 = privateRow) (hn : privateRow ∉ range new)
    (hm : mandatory ⊆ range old ∩ range new)
    (oldOpt : ∀ a : I ↪ R, mandatory ⊆ range a → a x0 = privateRow →
      (∑ c, w c (a c)) ≤ ∑ c, w c (old c) → range old ⊆ range a)
    (newOpt : ∀ a : I ↪ R, mandatory ⊆ range a → privateRow ∉ range a →
      (∑ c, w c (new c)) ≤ ∑ c, w c (a c)) :
    range old ⊆ insert privateRow (range new) := by
  classical
  rintro _ ⟨x,rfl⟩
  by_cases hx : old x ∈ range new
  · exact Or.inr hx
  by_cases hb : blockOf old new x = blockOf old new x0
  · have hd0 : old x0 ∉ range new := by rwa [h0]
    have hd' : old x ∉ range (WastlundMatchingExchange.flip old new (blockOf old new x0)) := by
      rw [← hb]
      exact dropped old new hx
    have he := one_lost old new _ hd' (dropped old new hd0)
    exact Or.inl ((congrArg old he).trans h0)
  · let b := blockOf old new x
    have hb0 : blockOf old new x0 ≠ b := Ne.symm hb
    have ho : WastlundMatchingExchange.flip old new b x0 = privateRow := by simpa [hb0] using h0
    have hno : privateRow ∉ range (other old new b) := by
      rintro ⟨z,hz⟩
      by_cases e : blockOf old new z = b
      · have hzx : z = x0 := old.injective ((by simpa [e] using hz : old z = privateRow).trans h0.symm)
        exact hb0 (hzx ▸ e)
      · exact hn ⟨z, by simpa [e] using hz⟩
    have nc := newOpt (other old new b) (hm.trans (other_common old new b)) hno
    have cs := conserve old new b w
    have oc : (∑ c, w c (WastlundMatchingExchange.flip old new b c)) ≤ ∑ c, w c (old c) := by linarith
    have oi := oldOpt (WastlundMatchingExchange.flip old new b) (hm.trans (flip_common old new b)) ho oc
    exact (dropped old new hx (oi ⟨x,rfl⟩)).elim

end WastlundMatchingNesting
