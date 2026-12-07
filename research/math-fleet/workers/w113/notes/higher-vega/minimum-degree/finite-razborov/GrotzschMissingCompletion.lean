import GrotzschOpposite

namespace W113.JinEndpoint

open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R2_H2_R2

/-- A canonical strict-degree input admits a saturated completion and an original
Grötzsch marking on which one fixed weight-nine profile is absent everywhere. -/
theorem exists_canonical_missing_completion {V : Type} [Fintype V]
    (G : SimpleGraph V) (hcf : G.CliqueFree 3) (hcol3 : ¬ G.Colorable 3)
    (hn : 0 < Fintype.card V)
    (hmin : ∀ x : V, Fintype.card V < 3 * (G.neighborSet x).ncard) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.CliqueFree 3 ∧
      (∀ a b : V, a ≠ b → ¬ H.Adj a b → ∃ c, H.Adj a c ∧ H.Adj b c) ∧
      (∀ z : V, Fintype.card V < 3 * (H.neighborSet z).ncard) ∧
      ∃ (v u : Fin 5 → V) (w : V), marked H v u w ∧ ∃ i : Fin 5,
        ∀ x : V, ¬ (∀ j : Fin 11, H.Adj x (mark v u w j) ↔ (ninePattern i).testBit j.val = true) := by
  classical
  obtain ⟨H, hle, hHcf, hHmax⟩ := OMA.R_Erdos128_erdos_128_R2.exists_maximal_triangleFree G hcf
  have hHcol3 : ¬ H.Colorable 3 := fun ⟨c⟩ =>
    hcol3 ⟨SimpleGraph.Coloring.mk c fun h => c.valid (hle h)⟩
  have hHmin (z : V) : Fintype.card V < 3 * (H.neighborSet z).ncard := by
    have hsub : G.neighborSet z ⊆ H.neighborSet z := fun _ h => hle h
    have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hh := hmin z
    omega
  have hHedge : ∃ u v : V, H.Adj u v := by
    have hne : Nonempty V := Fintype.card_pos_iff.mp hn
    obtain ⟨u⟩ := hne
    have hpos : 0 < (H.neighborSet u).ncard := by have := hHmin u; omega
    obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (H.neighborSet u).ncard ≠ 0)
    exact ⟨u, v, hv⟩
  -- Since ¬ H.Colorable 3, Proposition 3.7 forces an induced hexagon C_6 in H!
  have hC6 : ∃ a1 a2 a3 b1 b2 b3 : V,
      H.Adj a1 b2 ∧ H.Adj a1 b3 ∧ H.Adj a2 b1 ∧ H.Adj a2 b3 ∧ H.Adj a3 b1 ∧ H.Adj a3 b2 ∧
      ¬ H.Adj a1 b1 ∧ ¬ H.Adj a2 b2 ∧ ¬ H.Adj a3 b3 := by
    by_contra hno
    apply hHcol3
    apply prop_3_7_colorable3 H hHcf hHmax hHedge
    intro a1 a2 a3 b1 b2 b3 e12 e13 e21 e23 e31 e32 n1 n2
    by_contra n3
    exact hno ⟨a1, a2, a3, b1, b2, b3, e12, e13, e21, e23, e31, e32, n1, n2, n3⟩
  -- Lemma 3.1 gives a copy of the 11-vertex Grötzsch graph Υ in H!
  obtain ⟨a1, a2, a3, b1, b2, b3, e12, e13, e21, e23, e31, e32, n1, n2, n3⟩ := hC6
  obtain ⟨v, u, w, hgr⟩ := lemma_3_1 H hHcf hHmax hHmin a1 a2 a3 b1 b2 b3 e12 e13 e21 e23 e31 e32 n1 n2 n3
  obtain ⟨k, hk⟩ := missing_nine_signature H hHcf v u w hgr (fun x => (hHmin x).le)
  refine ⟨H, hle, hHcf, hHmax, hHmin, v, u, w, hgr, k, ?_⟩
  intro x hx
  apply hk x
  intro j
  unfold observed
  by_cases e : H.Adj x (mark v u w j)
  · rw [decide_eq_true e, (hx j).mp e]
  · have he : (ninePattern k).testBit j.val = false := by
      cases hb : (ninePattern k).testBit j.val
      · rfl
      · exact False.elim (e ((hx j).mpr hb))
    rw [decide_eq_false e, he]

#print axioms exists_canonical_missing_completion

end W113.JinEndpoint
