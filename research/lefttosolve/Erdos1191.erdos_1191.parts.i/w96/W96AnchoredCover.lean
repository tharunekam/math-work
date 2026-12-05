import FormalConjecturesUtil

/-! Finite extension bounds for the positive differences of a Sidon set. -/

namespace W96AnchoredCover

open scoped BigOperators

/-- A set of differences meeting one backward difference at each selected
upper endpoint must have at least as many elements as there are endpoints. -/
theorem difference_cover_bound (A E C : Finset ℕ) (hA : IsSidon (A : Set ℕ))
    (hE : E ⊆ A)
    (hhit : ∀ x ∈ E, ∃ a ∈ A, a < x ∧ x - a ∈ C) :
    E.card ≤ C.card := by
  classical
  let anchor (x : ℕ) := if h : x ∈ E then Classical.choose (hhit x h) else 0
  have spec (x : ℕ) (hx : x ∈ E) :
      anchor x ∈ A ∧ anchor x < x ∧ x - anchor x ∈ C := by
    simpa [anchor, hx] using Classical.choose_spec (hhit x hx)
  apply Finset.card_le_card_of_injOn (fun x : ℕ => x - anchor x)
  · intro x hx
    exact (spec x hx).2.2
  · intro x hx y hy hxy
    exact (Finset.IsSidon.eq_of_tsub hA (hE hx) (spec x hx).1 (hE hy) (spec y hy).1
      (spec x hx).2.1 (spec y hy).2.1 hxy).1

/-- Several disjoint blocks share the cost of a single difference cover.
Each region may choose different anchors for its certificates. -/
theorem disjoint_blocks_cover_bound {ι : Type*} (I : Finset ι)
    (A C : Finset ℕ) (E : ι → Finset ℕ) (hA : IsSidon (A : Set ℕ))
    (hE : ∀ i ∈ I, E i ⊆ A) (hdisj : (I : Set ι).PairwiseDisjoint E)
    (hhit : ∀ i ∈ I, ∀ x ∈ E i, ∃ a ∈ A, a < x ∧ x - a ∈ C) :
    (∑ i ∈ I, (E i).card) ≤ C.card := by
  classical
  rw [← Finset.card_biUnion hdisj]
  apply difference_cover_bound A _ C hA
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    exact hE i hi hxi
  · intro x hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    exact hhit i hi x hxi

/-- Two old anchors force a matching on the available differences. Any vertex
cover of the graph whose edges are the pairs {u,u+(b-a)} bound its size. -/
theorem two_anchor_cover_bound (A E U C : Finset ℕ) (hA : IsSidon (A : Set ℕ))
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a < b)
    (hE : E ⊆ A) (hlate : ∀ x ∈ E, b < x)
    (hU : ∀ x ∈ E, x - b ∈ U ∧ x - a ∈ U)
    (hcover : ∀ u ∈ U, u + (b - a) ∈ U → u ∈ C ∨ u + (b - a) ∈ C) :
    E.card ≤ C.card := by
  apply difference_cover_bound A E C hA hE
  intro x hx
  have hbx := hlate x hx
  have hd : x - b + (b - a) = x - a := by omega
  obtain ⟨hu, hv⟩ := hU x hx
  rw [← hd] at hv
  rcases hcover (x - b) hu hv with hc | hc
  · exact ⟨b, hb, hbx, hc⟩
  · exact ⟨a, ha, lt_trans hab hbx, hd ▸ hc⟩

/-- The prefix {1,2,7} leaves room for at most two marks in [10,15].
The differences 9 and 13 form an explicit two-element cover. -/
theorem prefix_1_2_7 (A E : Finset ℕ) (hA : IsSidon (A : Set ℕ))
    (h1 : 1 ∈ A) (h2 : 2 ∈ A) (h7 : 7 ∈ A) (hE : E ⊆ A)
    (hJ : E ⊆ Finset.Icc 10 15) : E.card ≤ 2 := by
  have hb : E.card ≤ ({9, 13} : Finset ℕ).card := by
    apply difference_cover_bound A E _ hA hE
    intro x hx
    have hxA := hE hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp (hJ hx)
    have hx12 : x ≠ 12 := by
      intro he
      subst x
      have hf := (Finset.IsSidon.eq_of_tsub hA hxA h7 h7 h2
        (by decide) (by decide) (by decide)).1
      omega
    have hx13 : x ≠ 13 := by
      intro he
      subst x
      have hf := (Finset.IsSidon.eq_of_tsub hA hxA h7 h7 h1
        (by decide) (by decide) (by decide)).1
      omega
    have hxv : x = 10 ∨ x = 11 ∨ x = 14 ∨ x = 15 := by omega
    rcases hxv with rfl | rfl | rfl | rfl
    · exact ⟨1, h1, by decide, by decide⟩
    · exact ⟨2, h2, by decide, by decide⟩
    · exact ⟨1, h1, by decide, by decide⟩
    · exact ⟨2, h2, by decide, by decide⟩
  exact hb.trans (by decide)

end W96AnchoredCover
