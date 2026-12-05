import Mathlib
import OrderDefinition
import W18Counting

namespace W68RegularOrder

open Finset SimpleGraph

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The twelve separate nonreturning two-step endpoints leave at most one
other vertex uncovered when the order is at most fourteen. -/
private theorem four_missing_subsingleton (reg : ∀ v, G.degree v = 4)
    (free : ¬ (cycleGraph 4).IsContained G) (small : n ≤ 14) (v : Fin n) :
    ((↑((univ.erase v) \ ((G.neighborFinset v).biUnion
      (fun u => (G.neighborFinset u).erase v))) : Set (Fin n))).Subsingleton := by
  classical
  let reached := (G.neighborFinset v).biUnion (fun u => (G.neighborFinset u).erase v)
  have size : reached.card = 12 := by
    calc
      reached.card = ∑ u ∈ G.neighborFinset v, ((G.neighborFinset u).erase v).card :=
        Finset.card_biUnion (W18Counting.deleted_neighbor_sets_disjoint G free v)
      _ = ∑ _u ∈ G.neighborFinset v, 3 := by
        apply Finset.sum_congr rfl
        intro u hu
        have mem := (G.mem_neighborFinset u v).mpr ((G.mem_neighborFinset v u).mp hu).symm
        rw [Finset.card_erase_of_mem mem, G.card_neighborFinset_eq_degree, reg]
      _ = 12 := by simp [G.card_neighborFinset_eq_degree, reg]
  have sub : reached ⊆ univ.erase v := by
    intro w hw
    obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp hw
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1, Finset.mem_univ _⟩
  apply Finset.card_le_one.mp
  change ((univ.erase v) \ reached).card ≤ 1
  rw [Finset.card_sdiff_of_subset sub, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin, size]
  omega

/-- The graph induced on the four neighbors is a matching. If one neighbor
were isolated, the other three would have degree one, contradicting handshaking. -/
theorem four_edge_triangle (reg : ∀ v, G.degree v = 4)
    (free : ¬ (cycleGraph 4).IsContained G) (small : n ≤ 14)
    {v x : Fin n} (hx : G.Adj v x) : ∃ u, G.Adj v u ∧ G.Adj x u := by
  classical
  by_contra isolated
  let reached := (G.neighborFinset v).biUnion (fun u => (G.neighborFinset u).erase v)
  have reach_iff {w : Fin n} (hw : w ≠ v) :
      w ∈ reached ↔ ∃ u, G.Adj v u ∧ G.Adj w u := by
    constructor
    · intro h
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp h
      exact ⟨u, (G.mem_neighborFinset v u).mp hu,
        ((G.mem_neighborFinset u w).mp (Finset.mem_erase.mp hwu).2).symm⟩
    · rintro ⟨u, hu, hwu⟩
      exact Finset.mem_biUnion.mpr ⟨u, (G.mem_neighborFinset v u).mpr hu,
        Finset.mem_erase.mpr ⟨hw, (G.mem_neighborFinset u w).mpr hwu.symm⟩⟩
  have xmiss : x ∈ (univ.erase v) \ reached :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hx.ne.symm, Finset.mem_univ _⟩,
      fun h => isolated ((reach_iff hx.ne.symm).mp h)⟩
  let H := G.induce (G.neighborSet v)
  let x₀ : G.neighborSet v := ⟨x, hx⟩
  have deg_zero : H.degree x₀ = 0 := by
    by_contra hn
    obtain ⟨u, hu⟩ := (H.degree_pos_iff_exists_adj x₀).mp (Nat.pos_of_ne_zero hn)
    exact isolated ⟨u.1, u.property, hu⟩
  have deg_one (w : G.neighborSet v) (hne : w ≠ x₀) : H.degree w = 1 := by
    have vw : G.Adj v w.val := w.property
    have reached_w : w.val ∈ reached := by
      by_contra hm
      have wmiss : w.val ∈ (univ.erase v) \ reached :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨vw.ne.symm, Finset.mem_univ _⟩, hm⟩
      exact hne (Subtype.ext ((four_missing_subsingleton G reg free small v) wmiss xmiss))
    obtain ⟨u, hu, hwu⟩ := (reach_iff vw.ne.symm).mp reached_w
    have pos : 0 < H.degree w :=
      (H.degree_pos_iff_exists_adj w).mpr ⟨⟨u, hu⟩, hwu⟩
    have le : H.degree w ≤ 1 := by
      rw [← H.card_neighborFinset_eq_degree, Finset.card_le_one]
      intro a ha b hb
      apply Subtype.ext
      exact W18Counting.common_neighbor_unique G free vw.ne a.property
        ((H.mem_neighborFinset w a).mp ha) b.property ((H.mem_neighborFinset w b).mp hb)
    omega
  have sum_three : ∑ w, H.degree w = 3 := by
    calc
      _ = (∑ w ∈ univ.erase x₀, H.degree w) + H.degree x₀ :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ x₀)).symm
      _ = (∑ _w ∈ univ.erase x₀, 1) + 0 := by
        rw [deg_zero]
        congr 1
        exact Finset.sum_congr rfl (fun w hw => deg_one w (Finset.mem_erase.mp hw).1)
      _ = 3 := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ x₀), G.card_neighborSet_eq_degree, reg]
  have parity := H.sum_degrees_eq_twice_card_edges
  omega

omit [DecidableRel G.Adj] in
/-- Identify the third vertex of a triangle containing two specified vertices. -/
private theorem four_third_vertex {s : Finset (Fin n)} (hs : G.IsNClique 3 s)
    {a b : Fin n} (hab : a ≠ b) (ha : a ∈ s) (hb : b ∈ s) :
    ∃ c, G.Adj a c ∧ G.Adj b c ∧ s = {a, b, c} := by
  classical
  let q := (s.erase a).erase b
  have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have size : q.card = 1 := by
    rw [show q = (s.erase a).erase b from rfl, Finset.card_erase_of_mem hb',
      Finset.card_erase_of_mem ha, hs.card_eq]
  obtain ⟨c, singleton⟩ := Finset.card_eq_one.mp size
  have hc : c ∈ q := by
    rw [singleton]
    simp
  have hc' := Finset.mem_erase.mp hc
  have hc'' := Finset.mem_erase.mp hc'.2
  refine ⟨c, hs.isClique ha hc''.2 hc''.1.symm, hs.isClique hb hc''.2 hc'.1.symm, ?_⟩
  ext z
  by_cases za : z = a
  · subst z
    simp [ha]
  by_cases zb : z = b
  · subst z
    simp [hb]
  have hz : z ∈ s ↔ z = c := by
    calc
      _ ↔ z ∈ q := by simp [q, za, zb]
      _ ↔ _ := by rw [singleton, Finset.mem_singleton]
  simpa [za, zb] using hz

/-- At order thirteen or fourteen, the unique triangles partition the edges. -/
theorem four_locally_linear (reg : ∀ v, G.degree v = 4)
    (free : ¬ (cycleGraph 4).IsContained G) (small : n ≤ 14) : G.LocallyLinear := by
  classical
  constructor
  · intro s hs t ht hst a ha b hb
    by_contra hab
    obtain ⟨c, hac, hbc, sc⟩ := four_third_vertex G (mem_cliqueSet_iff.mp hs) hab ha.1 hb.1
    obtain ⟨d, had, hbd, td⟩ := four_third_vertex G (mem_cliqueSet_iff.mp ht) hab ha.2 hb.2
    have cd := W18Counting.common_neighbor_unique G free hab hac hbc had hbd
    exact hst (by rw [sc, td, cd])
  · intro a b hab
    obtain ⟨c, hac, hbc⟩ := four_edge_triangle G reg free small hab
    exact ⟨{a,b,c}, is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩, by simp, by simp⟩

/-- Every nonempty four-regular graph without a four-cycle has at least fifteen vertices. -/
theorem four_necessary {n : ℕ} (h : HasOrder 4 n) : n = 0 ∨ 15 ≤ n := by
  classical
  by_cases hn : n = 0
  · exact Or.inl hn
  right
  by_contra! small
  obtain ⟨G, reg, free⟩ := h
  let : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have lower := W18Counting.min_degree_moore_bound G free 4 (fun w => Nat.le_of_eq (reg w).symm)
  have thirteen : 13 ≤ n := by simpa using lower
  have triangles := (four_locally_linear G (fun w => reg w) free (by omega)).card_edgeFinset
  have hand := G.sum_degrees_eq_twice_card_edges
  have degree_sum : ∑ w, G.degree w = n * 4 := by simp [reg]
  omega

end W68RegularOrder
