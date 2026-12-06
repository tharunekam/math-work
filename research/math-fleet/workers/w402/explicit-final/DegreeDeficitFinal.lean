import BipartiteFourFinal
import DegreeDeficit

namespace W402.Final

open SimpleGraph W402.DegreeDeficit

/-- The original bounded theorem extends to a total deficiency of two,
without a separate minimum-degree assumption. -/
theorem bounded_total_deficit_two (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lo : 3 ≤ Fintype.card V) (hi : Fintype.card V ≤ 21)
    (budget : deficit G ≤ 2) : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  obtain ⟨W, fw, H, dh, lower, upper, copy, floor, saved⟩ := exists_core V G lo (by omega)
  let marks := Finset.univ.filter (fun w => H.degree w < 3)
  have few : marks.card ≤ 2 := (count_low_vertices H).trans (saved.trans budget)
  have ordinary (w : W) (absent : w ∉ marks) : 3 ≤ H.degree w := by
    have bad : ¬ H.degree w < 3 := fun small => absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _, small⟩)
    omega
  obtain ⟨k, hk, ring⟩ := bounded_two_defects W H marks lower (upper.trans hi) few floor ordinary
  exact ⟨k, hk, ring.trans copy⟩

/-- A bipartite graph on 3–21 vertices with at most four missing degree units
contains a dyadic cycle. The bound permits vertices of degree zero or one. -/
theorem bounded_bipartite_total_deficit_four (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (color : V → Bool)
    (proper : ∀ {a b : V}, G.Adj a b → color a ≠ color b)
    (lo : 3 ≤ Fintype.card V) (hi : Fintype.card V ≤ 21) (budget : deficit G ≤ 4) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  classical
  obtain ⟨W, fw, H, dh, lower, upper, ⟨copy⟩, floor, saved⟩ := exists_core V G lo budget
  let marks := Finset.univ.filter (fun w => H.degree w < 3)
  have few : marks.card ≤ 4 := (count_low_vertices H).trans (saved.trans budget)
  have ordinary (w : W) (absent : w ∉ marks) : 3 ≤ H.degree w := by
    have bad : ¬ H.degree w < 3 := fun small => absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _, small⟩)
    omega
  obtain ⟨k, hk, ring⟩ := bounded_bipartite_four_defects W H (fun w => color (copy w))
    (fun edge => proper (copy.toHom.map_adj edge)) marks lower (upper.trans hi) few floor ordinary
  exact ⟨k, hk, ring.trans ⟨copy⟩⟩

/-- In the bounded range, minimum cycle length nine rules out the two smaller dyadic cycles. -/
theorem bounded_bipartite_girth_sixteen (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (color : V → Bool)
    (proper : ∀ {a b : V}, G.Adj a b → color a ≠ color b)
    (lo : 3 ≤ Fintype.card V) (hi : Fintype.card V ≤ 21) (budget : deficit G ≤ 4)
    (girth : ∀ (v : V) (p : G.Walk v v), p.IsCycle → 8 < p.length) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = 16 := by
  obtain ⟨k, hk, ⟨copy⟩⟩ := bounded_bipartite_total_deficit_four V G color proper lo hi budget
  have count : 2^k ≤ Fintype.card V := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding copy.toEmbedding
  have lower : 2 < 2^k := (by decide : 2 < 2^2).trans_le (Nat.pow_le_pow_right (by decide) hk)
  obtain ⟨v, p, cycle, length⟩ := (cycleGraph_isContained_iff lower).mp ⟨copy⟩
  have large := girth v p cycle
  have four : k ≤ 4 := by
    by_contra h
    have cap : 2^5 ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at cap
    omega
  interval_cases k <;> norm_num at length ⊢ <;> first | exact ⟨v, p, cycle, length⟩ | omega

/-- The registered two-colour deficiency hypotheses force a 16-cycle through order 21. -/
theorem bounded_color_budget_sixteen (V : Type) [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : G.Coloring Bool) (b : Bool)
    (atLeastTwo : 2 ≤ Fintype.card V) (atMostTwentyOne : Fintype.card V ≤ 21)
    (ordinary : ∀ v, c v = b → 3 ≤ G.degree v)
    (budget : (Finset.univ.sum (fun v => 3 - G.degree v)) ≤ 4)
    (girth : ∀ (v : V) (p : G.Walk v v), p.IsCycle → 8 < p.length) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = 16 := by
  classical
  have lo : 3 ≤ Fintype.card V := by
    by_contra tiny
    have two : Fintype.card V = 2 := by omega
    have misses (v : V) : c v ≠ b := by
      intro tag
      have degree := ordinary v tag
      have size := G.degree_lt_card_verts v
      omega
    have same (u v : V) : c u = c v := by
      have left := misses u
      have right := misses v
      cases hu : c u <;> cases hv : c v <;> cases b <;> simp_all
    have noEdges (u v : V) : ¬ G.Adj u v := fun edge => c.valid edge (same u v)
    have zero (v : V) : G.degree v = 0 := by
      rw [← G.card_neighborFinset_eq_degree v, Finset.card_eq_zero]
      ext u
      simp [noEdges]
    have cost : (Finset.univ.sum (fun v => 3 - G.degree v)) = 6 := by
      simp [zero, two]
    omega
  exact bounded_bipartite_girth_sixteen V G c (fun edge => c.valid edge) lo atMostTwentyOne budget girth

#print axioms bounded_color_budget_sixteen
#print axioms bounded_bipartite_girth_sixteen
#print axioms bounded_total_deficit_two
#print axioms bounded_bipartite_total_deficit_four

end W402.Final
