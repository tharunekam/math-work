import RamseyRowUnitDirections
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SetFamily.Shatter

namespace Erdos77RowBalls

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Disjoint witness and coordinate sets make ordinary red and blue
shattering equivalent despite both loopless graph conventions. -/
theorem compl_shatters_of_disjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (apart : Disjoint S T) (sh : (S.image (fun v => (G.neighborFinset v : Finset _))).Shatters T) :
    (S.image (fun v => (Gᶜ.neighborFinset v : Finset _))).Shatters T := by
  intro Q hQ
  obtain ⟨row,hrow,pattern⟩:=sh (show T\Q⊆T from Finset.sdiff_subset)
  obtain ⟨v,vS,rfl⟩:=Finset.mem_image.mp hrow
  refine ⟨Gᶜ.neighborFinset v,Finset.mem_image.mpr ⟨v,vS,rfl⟩,?_⟩
  ext x
  by_cases xT : x∈T
  · have ne : v≠x:=fun eq=> Finset.disjoint_left.mp apart vS (eq.symm ▸ xT)
    have h : x∈T∩G.neighborFinset v ↔ x∈T\Q := by rw [pattern]
    simp only [Finset.mem_inter,xT,true_and,SimpleGraph.mem_neighborFinset,Finset.mem_sdiff] at h
    simp only [Finset.mem_inter,xT,true_and,SimpleGraph.mem_neighborFinset,SimpleGraph.compl_adj]
    tauto
  · have xQ : x∉Q:=fun xp=>xT (hQ xp)
    simp only [Finset.mem_inter,xT,false_and,xQ]

/-- Losing a single coordinate always suffices to make the witness pool
disjoint. The surviving ground set supports every pattern in either color. -/
theorem delete_one_shatters_outside (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) (tn : T.Nonempty) (sh : (S.image (fun v => (G.neighborFinset v : Finset _))).Shatters T) :
    ∃a∈T,((S\T).image (fun v => (G.neighborFinset v : Finset _))).Shatters (T.erase a) ∧
      ((S\T).image (fun v => (Gᶜ.neighborFinset v : Finset _))).Shatters (T.erase a) := by
  classical
  obtain ⟨a,ha,absent⟩:=exists_missing_direction (T.image (fun v => (G.neighborFinset v : Finset _))) T tn Finset.card_image_le
  have realize (U : Finset V) (sub : U⊆T) :
      ∃v∈S,∀x∈T,(G.Adj v x ↔ x∈U) := by
    obtain ⟨row,hrow,cut⟩:=sh sub
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hrow
    refine ⟨v,hv,?_⟩
    intro x hx
    have eqn : x∈T∩G.neighborFinset v ↔ x∈U := by rw [cut]
    simpa only [Finset.mem_inter,hx,true_and,SimpleGraph.mem_neighborFinset] using eqn
  have outside : ((S\T).image (fun v => (G.neighborFinset v : Finset _))).Shatters (T.erase a) := by
    intro Q sub
    have qt:=sub.trans (Finset.erase_subset a T)
    have aq : a∉Q:=fun h=>Finset.notMem_erase a T (sub h)
    obtain ⟨u,us,tu⟩:=realize Q qt
    obtain ⟨v,vs,tv⟩:=realize (insert a Q) (Finset.insert_subset ha qt)
    have same (x : V) (hx : x∈T) (ne : x≠a) : G.Adj v x ↔ G.Adj u x := by
      rw [tv x hx,tu x hx,Finset.mem_insert]
      simp only [ne,false_or]
    have choose : ∃w∈S\T,∀x∈T.erase a,(G.Adj w x ↔ x∈Q) := by
      by_cases inside : u∈T
      · have out : v∉T := by
          intro vin
          apply absent
          refine ⟨G.neighborFinset v,Finset.mem_image.mpr ⟨v,vin,rfl⟩,
            G.neighborFinset u,Finset.mem_image.mpr ⟨u,inside,rfl⟩,?_,?_,?_⟩
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ((tv a ha).mpr (Finset.mem_insert_self _ _))
          · exact fun hit=>aq ((tu a ha).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hit))
          · intro x hx ne
            simpa only [SimpleGraph.mem_neighborFinset] using same x hx ne
        refine ⟨v,Finset.mem_sdiff.mpr ⟨vs,out⟩,?_⟩
        intro x hx
        obtain ⟨ne,xt⟩:=Finset.mem_erase.mp hx
        exact (same x xt ne).trans (tu x xt)
      · exact ⟨u,Finset.mem_sdiff.mpr ⟨us,inside⟩,fun x hx=>tu x (Finset.mem_erase.mp hx).2⟩
    obtain ⟨w,hw,test⟩:=choose
    refine ⟨G.neighborFinset w,Finset.mem_image.mpr ⟨w,hw,rfl⟩,?_⟩
    ext x
    by_cases xx : x∈T.erase a
    · simpa only [Finset.mem_inter,xx,true_and,SimpleGraph.mem_neighborFinset] using test x xx
    · have xq : x∉Q:=fun h=>xx (sub h)
      simp only [Finset.mem_inter,xx,false_and,xq]
  have apart : Disjoint (S\T) (T.erase a) := by
    apply Finset.disjoint_left.mpr
    intro x xs xt
    exact (Finset.mem_sdiff.mp xs).2 (Finset.mem_erase.mp xt).2
  exact ⟨a,ha,outside,compl_shatters_of_disjoint G apart outside⟩

/-- For any selected witnesses S, complementing the graph changes the
VC dimension of the restricted ordinary neighborhood family by at most one. -/
theorem neighborhood_vc_le_compl_succ (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    (S.image (fun v => (G.neighborFinset v : Finset _))).vcDim≤(S.image (fun v => (Gᶜ.neighborFinset v : Finset _))).vcDim+1 := by
  change (S.image (fun v => (G.neighborFinset v : Finset _))).shatterer.sup Finset.card≤_
  apply Finset.sup_le
  intro T ht
  by_cases nt : T.Nonempty
  · obtain ⟨a,ha,_,blue⟩:=delete_one_shatters_outside G S T nt (Finset.mem_shatterer.mp ht)
    have sub : (S\T).image (fun v => (Gᶜ.neighborFinset v : Finset _))⊆S.image (fun v => (Gᶜ.neighborFinset v : Finset _)) :=
      Finset.image_subset_image Finset.sdiff_subset
    have dim:=blue.card_le_vcDim.trans (Finset.vcDim_mono sub)
    rw [Finset.card_erase_of_mem ha] at dim
    omega
  · have empty : T=∅:=Finset.not_nonempty_iff_eq_empty.mp nt
    rw [empty,Finset.card_empty]
    exact Nat.zero_le _

theorem neighborhood_vc_complement_gap (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) :
    (S.image (fun v => (G.neighborFinset v : Finset _))).vcDim≤(S.image (fun v => (Gᶜ.neighborFinset v : Finset _))).vcDim+1 ∧
    (S.image (fun v => (Gᶜ.neighborFinset v : Finset _))).vcDim≤(S.image (fun v => (G.neighborFinset v : Finset _))).vcDim+1 := by
  have double (v : V) : Gᶜᶜ.neighborFinset v=G.neighborFinset v := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset,SimpleGraph.compl_adj]
    constructor
    · rintro ⟨ne,h⟩
      by_contra absent
      exact h ⟨ne,absent⟩
    · intro edge
      exact ⟨G.ne_of_adj edge, fun wrong => wrong.2 edge⟩
  have back := neighborhood_vc_le_compl_succ Gᶜ S
  simp_rw [double] at back
  exact ⟨neighborhood_vc_le_compl_succ G S,back⟩

end Erdos77RowBalls

#print axioms Erdos77RowBalls.compl_shatters_of_disjoint
#print axioms Erdos77RowBalls.delete_one_shatters_outside
#print axioms Erdos77RowBalls.neighborhood_vc_le_compl_succ
#print axioms Erdos77RowBalls.neighborhood_vc_complement_gap
