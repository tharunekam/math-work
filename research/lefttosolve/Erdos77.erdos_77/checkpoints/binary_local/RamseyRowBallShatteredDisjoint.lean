import RamseyRowBallShatteredPins

namespace Erdos77RowBalls

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Removing a small coordinate set from a shattered pool makes all
remaining binary patterns realizable outside the original pool. -/
theorem disjoint_shattering (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T E : Finset V) (sh : (S.image G.neighborFinset).Shatters T)
    (eT : E⊆T) (more : T.card<2^E.card) :
    ((S\T).image G.neighborFinset).Shatters (T\E) := by
  classical
  let sig:=fun v : V=>E∩G.neighborFinset v
  have small : (T.image sig).card<E.powerset.card :=
    (Finset.card_image_le.trans_lt more).trans_eq (Finset.card_powerset E).symm
  obtain ⟨P,hP,absent⟩:=Finset.exists_mem_notMem_of_card_lt_card small
  have pE:=Finset.mem_powerset.mp hP
  intro Q hQ
  have req : P∪Q⊆T:=Finset.union_subset (pE.trans eT) (hQ.trans Finset.sdiff_subset)
  obtain ⟨row,hrow,pat⟩:=sh req
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hrow
  have test (x : V) (hx : x∈T) : G.Adj v x ↔ x∈P ∨ x∈Q := by
    have hh : x∈T∩G.neighborFinset v ↔ x∈P∪Q := by rw [pat]
    simpa only [Finset.mem_inter,hx,true_and,SimpleGraph.mem_neighborFinset,Finset.mem_union] using hh
  have pv : sig v=P := by
    ext x
    constructor
    · intro xx
      obtain ⟨xe,xa⟩:=Finset.mem_inter.mp xx
      obtain ok|bad:=(test x (eT xe)).mp (SimpleGraph.mem_neighborFinset.mp xa)
      · exact ok
      · exact ((Finset.mem_sdiff.mp (hQ bad)).2 xe).elim
    · intro xp
      exact Finset.mem_inter.mpr ⟨pE xp,SimpleGraph.mem_neighborFinset.mpr
        ((test x (eT (pE xp))).mpr (Or.inl xp))⟩
  have out : v∉T:=fun vx=>absent (Finset.mem_image.mpr ⟨v,vx,pv⟩)
  refine ⟨G.neighborFinset v,Finset.mem_image.mpr ⟨v,Finset.mem_sdiff.mpr ⟨hv,out⟩,rfl⟩,?_⟩
  ext x
  constructor
  · intro xx
    obtain ⟨xt,xa⟩:=Finset.mem_inter.mp xx
    obtain ⟨ht,he⟩:=Finset.mem_sdiff.mp xt
    obtain bad|ok:=(test x ht).mp (SimpleGraph.mem_neighborFinset.mp xa)
    · exact (he (pE bad)).elim
    · exact ok
  · intro xq
    have xm:=hQ xq
    exact Finset.mem_inter.mpr ⟨xm,SimpleGraph.mem_neighborFinset.mpr
      ((test x (Finset.mem_sdiff.mp xm).1).mpr (Or.inr xq))⟩

/-- Disjoint witness and coordinate sets make ordinary red and blue
shattering equivalent despite both loopless graph conventions. -/
theorem compl_shatters_of_disjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (apart : Disjoint S T) (sh : (S.image G.neighborFinset).Shatters T) :
    (S.image Gᶜ.neighborFinset).Shatters T := by
  intro Q hQ
  obtain ⟨row,hrow,pattern⟩:=sh (show T\Q⊆T from Finset.sdiff_subset)
  obtain ⟨v,vS,rfl⟩:=Finset.mem_image.mp hrow
  refine ⟨Gᶜ.neighborFinset v,Finset.mem_image.mpr ⟨v,vS,rfl⟩,?_⟩
  ext x
  by_cases xT : x∈T
  · have ne : v≠x:=fun eq=> Finset.disjoint_left.mp apart vS (eq.symm ▸ xT)
    have h : x∈T∩G.neighborFinset v ↔ x∈T\Q := by rw [pattern]
    simp only [Finset.mem_inter,xT,true_and,SimpleGraph.mem_neighborFinset,Finset.mem_sdiff] at h
    simp only [Finset.mem_inter,xT,true_and,SimpleGraph.mem_neighborFinset,SimpleGraph.compl_adj,ne]
    tauto
  · have xQ : x∉Q:=fun xp=>xT (hQ xp)
    simp only [Finset.mem_inter,xT,false_and,xQ]

/-- Coordinate reservation removes the additive s correction for either
color of the Ramsey pin clique. -/
theorem shattered_offdiag_disjoint_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T E : Finset V) {s k : ℕ} (hsk : s≤k) (eT : E⊆T) (more : T.card<2^E.card)
    (large : SimpleGraph.diagonalRamsey s≤(T\E).card)
    (sh : (S.image G.neighborFinset).Shatters T) (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) :
    2^((T\E).card-s)≤SimpleGraph.classicalRamsey (k-s) k-1 := by
  have rsh:=disjoint_shattering G S T E sh eT more
  have apart : Disjoint (S\T) (T\E) := by
    apply Finset.disjoint_left.mpr
    intro x ha hb
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
  obtain ⟨C,hC,cl⟩|⟨C,hC,cl⟩:=Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G s s (T\E) large
  · exact red_clique_shattered_bound G (S\T) (T\E) C hsk hC rsh cl red blue
  · exact red_clique_shattered_bound Gᶜ (S\T) (T\E) C hsk hC
      (compl_shatters_of_disjoint G apart rsh) cl blue (by simpa only [compl_compl] using red)

end Erdos77RowBalls

#print axioms Erdos77RowBalls.disjoint_shattering
#print axioms Erdos77RowBalls.compl_shatters_of_disjoint
#print axioms Erdos77RowBalls.shattered_offdiag_disjoint_bound
