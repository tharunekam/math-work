import NearFullPairs

namespace W64.PairPalette

open Finset

/-- A proper extension of the heavy colors assigns each pair a color from its list. -/
theorem listed_of_support_coloring {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n) (pair : ∀ a ∈ P, a.card = 2)
    (large : ∀ A ∈ H, 3 ≤ A.card) (d : Finset (Fin n) → Fin n)
    (keep : ∀ A ∈ H, d A = c A)
    (proper : ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).Nonempty → d a ≠ d b) :
    ∀ a ∈ P, d a ∈ supportList H c a := by
  intro a ha
  by_contra missing
  obtain ⟨A,hA,hit,color⟩ := not_mem_supportList_iff.mp missing
  have apart : a ≠ A := by
    intro eqn
    have small := pair a ha
    have big := large A hA
    rw [eqn] at small
    omega
  exact proper a (mem_union_left H ha) A (mem_union_right P hA) apart hit
    (color.symm.trans (keep A hA).symm)

/-- All pairs admitting k can be colored together if they form a matching.
Up to n−1 remaining pairs extend the heavy coloring while avoiding k. -/
theorem color_of_matching_color {n : ℕ} (P H : Finset (Finset (Fin n))) (hn : 8 ≤ n)
    (pair : ∀ e ∈ P, e.card = 2) (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).card ≤ 1)
    (c : Finset (Fin n) → Fin n) (inj : Set.InjOn c (H : Set (Finset (Fin n))))
    (k : Fin n)
    (matching : ∀ a ∈ P, k ∈ supportList H c a →
      ∀ b ∈ P, k ∈ supportList H c b → a ≠ b → Disjoint a b)
    (few : (P.filter (fun a => k ∉ supportList H c a)).card + 1 ≤ n) :
    ∃ d : Finset (Fin n) → Fin n, (∀ A ∈ H, d A = c A) ∧
      ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).Nonempty → d a ≠ d b := by
  classical
  let Q := P.filter (fun a => k ∉ supportList H c a)
  have sub : Q ⊆ P := filter_subset _ _
  have both : Q ∪ H ⊆ P ∪ H := by
    intro a ha
    rcases mem_union.mp ha with q | h
    · exact mem_union_left H (sub q)
    · exact mem_union_right P h
  have rank (a) (ha : a ∈ Q) := pair a (sub ha)
  obtain ⟨d,keep,proper⟩ := color_near_full_pairs Q H hn few rank large
    (fun a ha b hb => linear a (both ha) b (both hb)) c inj
  have onQ := listed_of_support_coloring Q H c rank large d keep proper
  have avoids (e) (he : e ∈ Q) : d e ≠ k := fun eqn =>
    (mem_filter.mp he).2 (eqn ▸ onQ e he)
  let g (e : Finset (Fin n)) := if e ∈ Q then d e else k
  have allowed (a) (ha : a ∈ P) (out : a ∉ Q) : k ∈ supportList H c a := by
    by_contra no
    exact out (mem_filter.mpr ⟨ha,no⟩)
  apply assemble_listed_pairs P H c pair large inj g
  · intro a ha
    by_cases q : a ∈ Q
    · simpa only [g, if_pos q] using onQ a q
    · simpa only [g, if_neg q] using allowed a ha q
  · intro a ha b hb ne hit
    by_cases qa : a ∈ Q <;> by_cases qb : b ∈ Q
    · simpa only [g, if_pos qa, if_pos qb] using
        proper a (mem_union_left H qa) b (mem_union_left H qb) ne hit
    · simpa only [g, if_pos qa, if_neg qb] using avoids a qa
    · simpa only [g, if_neg qa, if_pos qb] using (avoids b qb).symm
    · exact ((not_disjoint_iff_nonempty_inter.mpr hit)
        (matching a ha (allowed a ha qa) b hb (allowed b hb qb) ne)).elim

end W64.PairPalette
