import RowCertificate
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace W402

open SimpleGraph

/-- Restriction to a connected component preserves every degree and cannot
increase either the number of exceptional vertices or the graph order. -/
theorem connected_reduction
    (connectedCase : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj]
      (S : Finset X), H.Connected → 3 ≤ Fintype.card X → Fintype.card X ≤ 21 →
      S.card ≤ 2 → (∀ x, 2 ≤ H.degree x) → (∀ x ∉ S, 3 ≤ H.degree x) → Dyadic H)
    (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset V) (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ 21)
    (few : M.card ≤ 2) (floor : ∀ v, 2 ≤ G.degree v)
    (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) : Dyadic G := by
  classical
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  let C := G.connectedComponentMk r
  let H := G.induce C.supp
  let S : Finset C := Finset.univ.filter fun x => x.val ∈ M
  have degree (x : C) : H.degree x = G.degree x.val := by
    apply SimpleGraph.degree_induce_of_neighborSet_subset
    intro y hy
    exact C.mem_supp_of_adj_mem_supp x.property hy
  let embed : C ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have marks : S.card ≤ M.card := by
    have incl : S.map embed ⊆ M := by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hv
      exact (Finset.mem_filter.mp hx).2
    simpa only [Finset.card_map] using Finset.card_le_card incl
  have restrictedFloor (x : C) : 2 ≤ H.degree x := by rw [degree]; exact floor _
  have restrictedOrdinary (x : C) (notMarked : x ∉ S) : 3 ≤ H.degree x := by
    rw [degree]
    apply ordinary
    intro inM
    exact notMarked (Finset.mem_filter.mpr ⟨Finset.mem_univ x, inM⟩)
  let center : C := ⟨r, G.connectedComponentMk_mem⟩
  have lower : 3 ≤ Fintype.card C := by
    have h := (restrictedFloor center).trans_lt (H.degree_lt_card_verts center)
    omega
  have upper := (Fintype.card_le_of_injective embed embed.injective).trans cap
  obtain ⟨k,hk,cycle⟩ := connectedCase C H S C.connected_toSimpleGraph lower upper
    (marks.trans few) restrictedFloor restrictedOrdinary
  exact ⟨k,hk,cycle.trans ⟨SimpleGraph.Copy.induce G C.supp⟩⟩

end W402
