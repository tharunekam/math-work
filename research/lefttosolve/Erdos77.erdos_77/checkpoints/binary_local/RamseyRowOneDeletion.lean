import RamseyRowUnitDirections
import RamseyRowBallShatteredDisjoint

namespace Erdos77RowBalls

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Losing a single coordinate always suffices to make the witness pool
disjoint. The surviving ground set supports every pattern in either color. -/
theorem delete_one_shatters_outside (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) (tn : T.Nonempty) (sh : (S.image G.neighborFinset).Shatters T) :
    ∃a∈T,((S\T).image G.neighborFinset).Shatters (T.erase a) ∧
      ((S\T).image Gᶜ.neighborFinset).Shatters (T.erase a) := by
  classical
  obtain ⟨a,ha,absent⟩:=exists_missing_direction (T.image G.neighborFinset) T tn Finset.card_image_le
  have realize (U : Finset V) (sub : U⊆T) :
      ∃v∈S,∀x∈T,(G.Adj v x ↔ x∈U) := by
    obtain ⟨row,hrow,cut⟩:=sh sub
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hrow
    refine ⟨v,hv,?_⟩
    intro x hx
    have eqn : x∈T∩G.neighborFinset v ↔ x∈U := by rw [cut]
    simpa only [Finset.mem_inter,hx,true_and,SimpleGraph.mem_neighborFinset] using eqn
  have outside : ((S\T).image G.neighborFinset).Shatters (T.erase a) := by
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
          · exact SimpleGraph.mem_neighborFinset.mpr ((tv a ha).mpr (Finset.mem_insert_self _ _))
          · exact fun hit=>aq ((tu a ha).mp (SimpleGraph.mem_neighborFinset.mp hit))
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

/-- A shattered t-set with t>R(s,s) forces the corrected actual
off-diagonal bound after losing just one coordinate. -/
theorem shattered_one_loss_offdiag (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) {s k : ℕ} (hsk : s≤k) (large : SimpleGraph.diagonalRamsey s<T.card)
    (sh : (S.image G.neighborFinset).Shatters T) (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) :
    2^(T.card-1-s)≤SimpleGraph.classicalRamsey (k-s) k-1 := by
  obtain ⟨a,ha,rsh,bsh⟩:=delete_one_shatters_outside G S T (Finset.card_pos.mp (by omega)) sh
  have card:=Finset.card_erase_of_mem ha
  have room : SimpleGraph.diagonalRamsey s≤(T.erase a).card := by omega
  rw [←card]
  obtain ⟨C,hC,cl⟩|⟨C,hC,cl⟩:=Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G s s (T.erase a) room
  · exact red_clique_shattered_bound G (S\T) (T.erase a) C hsk hC rsh cl red blue
  · exact red_clique_shattered_bound Gᶜ (S\T) (T.erase a) C hsk hC bsh cl blue
      (by simpa only [compl_compl] using red)

end Erdos77RowBalls

#print axioms Erdos77RowBalls.delete_one_shatters_outside
#print axioms Erdos77RowBalls.shattered_one_loss_offdiag
