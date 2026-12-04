/- SPDX-License-Identifier: Apache-2.0
A full set of opposite vertices of induced pentagons over an edge can be
retained while requiring all three interior vertices to avoid a finite list.
-/
import W19MixedPentagonPayoff
namespace W19PentagonFreshInteriors
open Set Ordinal W19OmegaRows W19MixedPentagonPayoff
noncomputable section

theorem avoid (G : SimpleGraph Carrier) (free : G.CliqueFree 3) {S : Set Carrier}
    (noCopy : ∀ I⊆S,G.IsIndepSet I → typeLT I≠target) {T : Set Carrier} (sub : T⊆S)
    (full : typeLT T=target) (bad : List Carrier) :
    ∃ U⊆T,typeLT U=target ∧ ∀ y∈U,∀ v∈bad,y≠v ∧ ¬G.Adj v y := by
  induction bad with
  | nil => exact ⟨T,Subset.rfl,full,by simp⟩
  | cons v vs ih =>
    obtain ⟨U,ut,fu,rest⟩ := ih
    let B := S∩G.neighborSet v
    have sb : typeLT B<target := lt_of_le_of_ne ((type_set_le _).trans carrier_type.le)
      (noCopy _ inter_subset_left (fun x hx y hy neq =>
        G.isIndepSet_neighborSet_of_triangleFree free v hx.2 hy.2 neq))
    have one : typeLT ({v} : Set Carrier)=1 := by simp [type_fintype]
    have small : typeLT ({v} : Set Carrier)<target :=
      one ▸ (one_lt_opow.mpr ⟨one_lt_omega0,opow_ne_zero _ omega0_ne_zero⟩)
    have ft := W19NeighborhoodPruning.delete_small carrier_type _ fu B sb
    refine ⟨(U \ B) \ {v},fun _ h => ut h.1.1,W19NeighborhoodPruning.delete_small carrier_type _ ft _ small,?_⟩
    intro y hy w hw
    rcases List.mem_cons.mp hw with rfl|old
    · exact ⟨fun eq => hy.2 (Set.mem_singleton_iff.mpr eq),fun adj => hy.1.2 ⟨sub (ut hy.1.1),adj⟩⟩
    · exact rest y hy.1.1 w old

theorem fresh (G : SimpleGraph Carrier) (free : G.CliqueFree 3) {S : Set Carrier}
    (noCopy : ∀ I⊆S,G.IsIndepSet I → typeLT I≠target) {u v : Carrier} (edge : linked G S u v)
    (bad : List Carrier) :
    ∃ U⊆S,typeLT U=target ∧ ∀ y∈U,
      (∀ w∈bad,¬G.Adj w y) ∧ ∃ emb : (SimpleGraph.cycleGraph 5) ↪g G,
        emb 0=u ∧ emb 1=v ∧ emb 3=y ∧ Set.range emb⊆S ∧ emb 2∉bad ∧ emb 3∉bad ∧ emb 4∉bad := by
  obtain ⟨_,T,ts,full,all⟩ := edge
  obtain ⟨U,ut,full,clear⟩ := avoid G free noCopy ts full bad
  refine ⟨U,ut.trans ts,full,?_⟩
  intro y hy
  obtain ⟨e,uv,vw,yy,inS⟩ := all y (ut hy)
  have left : G.Adj (e 2) y := yy ▸ e.map_rel_iff.mpr (show (SimpleGraph.cycleGraph 5).Adj 2 3 by decide)
  have right : G.Adj (e 4) y := yy ▸ e.map_rel_iff.mpr (show (SimpleGraph.cycleGraph 5).Adj 4 3 by decide)
  exact ⟨fun w hw => (clear y hy w hw).2,e,uv,vw,yy,inS,
    fun h => (clear y hy _ h).2 left,fun h => (clear y hy _ h).1 yy.symm,fun h => (clear y hy _ h).2 right⟩

end
end W19PentagonFreshInteriors
