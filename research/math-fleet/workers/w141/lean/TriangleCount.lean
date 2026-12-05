import Mathlib.Combinatorics.SimpleGraph.Triangle.Basic

namespace Erdos64C8

open SimpleGraph

/-- Two vertices determine the third vertex of a particular three-clique. -/
private theorem thirdOfTriangle {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {s : Finset V} (hs : G.IsNClique 3 s) {a b : V} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) :
    ∃ c, G.Adj a c ∧ G.Adj b c ∧ s = {a, b, c} := by
  have hlt : ({a, b} : Finset V).card < s.card := by
    simpa only [Finset.card_pair hab, hs.card_eq] using (by decide : 2 < 3)
  obtain ⟨c, hc, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hca : c ≠ a ∧ c ≠ b := ⟨fun h => hout (by simp [h]), fun h => hout (by simp [h])⟩
  have hac := hs.isClique ha hc hca.1.symm
  have hbc := hs.isClique hb hc hca.2.symm
  have htri : G.IsNClique 3 {a, b, c} :=
    is3Clique_triple_iff.mpr ⟨hs.isClique ha hb hab, hac, hbc⟩
  refine ⟨c, hac, hbc, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · exact Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc))
  · exact (hs.card_eq.trans htri.card_eq.symm).le

/-- An edge with a unique common neighbor belongs to a unique three-clique. -/
theorem locallyLinearOfUniqueCommonNeighbor {V : Type*} (G : SimpleGraph V)
    (common : ∀ ⦃a b⦄, G.Adj a b → ∃! c, G.Adj a c ∧ G.Adj b c) :
    G.LocallyLinear := by
  classical
  constructor
  · intro s hs t ht hst x hx y hy
    by_contra hxy
    have hs' := mem_cliqueSet_iff.mp hs
    have ht' := mem_cliqueSet_iff.mp ht
    obtain ⟨c, hxc, hyc, hsc⟩ := thirdOfTriangle hs' hx.1 hy.1 hxy
    obtain ⟨d, hxd, hyd, htd⟩ := thirdOfTriangle ht' hx.2 hy.2 hxy
    have hcd := (common (hs'.isClique hx.1 hy.1 hxy)).unique
      (show G.Adj x c ∧ G.Adj y c from ⟨hxc, hyc⟩)
      (show G.Adj x d ∧ G.Adj y d from ⟨hxd, hyd⟩)
    exact hst (by rw [hsc, htd, hcd])
  · intro a b hab
    obtain ⟨c, hc, _⟩ := common hab
    exact ⟨{a, b, c}, is3Clique_triple_iff.mpr ⟨hab, hc.1, hc.2⟩, by simp, by simp⟩

theorem threeDvdEdgeCountOfUniqueCommonNeighbor {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (common : ∀ ⦃a b⦄, G.Adj a b → ∃! c, G.Adj a c ∧ G.Adj b c) :
    3 ∣ G.edgeFinset.card := by
  classical
  exact ⟨_, (locallyLinearOfUniqueCommonNeighbor G common).card_edgeFinset⟩

end Erdos64C8
