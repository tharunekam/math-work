import RamseyModuleDistinguish

namespace Erdos77Modules

open Erdos77Bounds Erdos77Research

private theorem ramsey_mono {a b c d : ℕ} (ac : a≤c) (bd : b≤d) :
    SimpleGraph.classicalRamsey a b≤SimpleGraph.classicalRamsey c d:=by
  by_contra! bad
  obtain ⟨G,red,blue⟩:=exists_ramseyFree_of_lt (k:=a) (l:=b) bad
  rcases classicalRamsey_attained c d G with x|x
  · exact x.not_cliqueFree (red.mono ac)
  · exact x.not_cliqueFree (blue.mono bd)

private theorem trim_through {X : Type*} [DecidableEq X] (G : SimpleGraph X) {P : Finset X}
    {n s : ℕ} {v : X} (hit : G.IsNClique n P) (hv : v∈P) (small : s≤n) (pos : 0<s) :
    ∃Q : Finset X,v∈Q ∧ G.IsNClique s Q:=by
  have cut : s-1≤(P.erase v).card:=by rw [Finset.card_erase_of_mem hv,hit.card_eq];omega
  obtain ⟨U,sub,num⟩:=Finset.exists_subset_card_eq cut
  have absent : v∉U:=fun h=>(Finset.mem_erase.mp (sub h)).1 rfl
  have inside : insert v U⊆P:=Finset.insert_subset hv (sub.trans (Finset.erase_subset _ _))
  refine ⟨insert v U,Finset.mem_insert_self _ _,hit.isClique.subset inside,?_⟩
  rw [Finset.card_insert_of_notMem absent,num]
  omega

private theorem card_lift {X : Type*} [DecidableEq X] {P M : Finset X} (sub : P⊆M) :
    (P.subtype (·∈M)).card=P.card:=by
  have eqn:=Finset.subtype_map_of_mem (p:=fun x=>x∈M) (s:=P) (fun _ h=>sub h)
  simpa only [Finset.card_map] using congrArg Finset.card eqn

/-- At every smaller threshold s and through every fixed vertex, a set of at
most 2s−1 vertices distinguishes at least R(s+1)−1−|S| external vertices.
The witness set is the union of red and blue s-cliques meeting at the anchor. -/
theorem every_vertex_all_scales {X : Type*} [Fintype X] (A : SimpleGraph X) {n s : ℕ}
    (pos : 0<s) (small : s≤n)
    (critical : SimpleGraph.diagonalRamsey (n+1)≤Fintype.card X+1)
    (red : A.CliqueFree (n+1)) (blue : Aᶜ.CliqueFree (n+1)) (v : X) :
    ∃M : Finset X,v∈M ∧ M.card≤2*s-1 ∧
      SimpleGraph.diagonalRamsey (s+1)≤M.card+(distinguishers A M).card+1:=by
  classical
  have exactCut : ∀C : SimpleGraph (Option X),¬(C.CliqueFree (n+1)∧Cᶜ.CliqueFree (n+1)):=by
    intro C
    exact diagonalRamsey_property_of_card (n+1) (by simpa only [Fintype.card_option] using critical) C
  obtain ⟨⟨P,vP,p⟩,⟨Q,vQ,q⟩⟩:=both_colors_cover_of_no_extension red blue exactCut v
  obtain ⟨U,vu,ur⟩:=trim_through A p vP small pos
  obtain ⟨T,vt,tb⟩:=trim_through Aᶜ q vQ small pos
  let M:=U∪T
  let H:=A.induce (M : Set X)
  have uu : U⊆M:=Finset.subset_union_left
  have tt : T⊆M:=Finset.subset_union_right
  have rwit : H.IsClique (U.subtype (·∈M)):=by
    intro x hx y hy ne
    exact ur.isClique (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hy) (fun h=>ne (Subtype.ext h))
  have bwit : Hᶜ.IsClique (T.subtype (·∈M)):=by
    intro x hx y hy ne
    exact ⟨ne,(tb.isClique (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hy)
      (fun h=>ne (Subtype.ext h))).2⟩
  have ru:=rwit.card_le_cliqueNum
  have bt:=bwit.card_le_cliqueNum
  rw [card_lift uu,ur.card_eq] at ru
  rw [card_lift tt,tb.card_eq] at bt
  have dim : SimpleGraph.diagonalRamsey (s+1)≤SimpleGraph.classicalRamsey (H.cliqueNum+1) (Hᶜ.cliqueNum+1):=
    ramsey_mono (Nat.succ_le_succ ru) (Nat.succ_le_succ bt)
  have localBound:=(every_subset_deficits A M
    (by simpa only [SimpleGraph.diagonalRamsey] using critical) red blue).1
  refine ⟨M,uu vu,?_,dim.trans localBound⟩
  have inter : 0<(U∩T).card:=Finset.card_pos.mpr ⟨v,Finset.mem_inter.mpr ⟨vu,vt⟩⟩
  have card:=Finset.card_union_add_card_inter U T
  rw [ur.card_eq,tb.card_eq] at card
  change (U∪T).card≤2*s-1
  omega

end Erdos77Modules

#print axioms Erdos77Modules.every_vertex_all_scales
