import RamseyRowBallShatter
import Support

namespace Erdos77RowBalls

open Erdos77Moments
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices in S whose graph row has exactly the requested restriction on E. -/
def pinFiber (G : SimpleGraph V) [DecidableRel G.Adj] (S E P : Finset V) : Finset V :=
  S.filter (fun v => E∩G.neighborFinset v=P)

/-- Shattering T supplies one distinct row per residual pattern, even
after an arbitrary prescription P is fixed on E. -/
theorem shattered_fiber_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T E P : Finset V) (sh : (S.image (fun v => (G.neighborFinset v : Finset _))).Shatters T)
    (eT : E⊆T) (pE : P⊆E) :
    2^(T.card-E.card)≤(pinFiber G S E P).card := by
  classical
  let U:=T\E
  let F:=pinFiber G S E P
  let readRow:=fun v : V => U∩G.neighborFinset v
  have cover : U.powerset⊆F.image readRow := by
    intro X hX
    have subset:=Finset.mem_powerset.mp hX
    have req : P∪X⊆T := Finset.union_subset (pE.trans eT)
      (subset.trans Finset.sdiff_subset)
    obtain ⟨row,hrow,pat⟩:=sh req
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hrow
    have test (x : V) (hx : x∈T) : G.Adj v x ↔ x∈P ∨ x∈X := by
      have h : x∈T∩G.neighborFinset v ↔ x∈P∪X := by rw [pat]
      simpa only [Finset.mem_inter,hx,true_and,SimpleGraph.mem_neighborFinset,Finset.mem_union] using h
    have fiber : v∈F := by
      apply Finset.mem_filter.mpr
      refine ⟨hv,?_⟩
      ext x
      constructor
      · intro both
        obtain ⟨he,hn⟩:=Finset.mem_inter.mp both
        obtain ok|outside:=(test x (eT he)).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hn)
        · exact ok
        · exact ((Finset.mem_sdiff.mp (subset outside)).2 he).elim
      · intro hit
        have he:=pE hit
        exact Finset.mem_inter.mpr ⟨he,(SimpleGraph.mem_neighborFinset _ _ _).mpr ((test x (eT he)).mpr (Or.inl hit))⟩
    refine Finset.mem_image.mpr ⟨v,fiber,?_⟩
    ext x
    constructor
    · intro both
      obtain ⟨hu,hn⟩:=Finset.mem_inter.mp both
      obtain ⟨ht,ne⟩:=Finset.mem_sdiff.mp hu
      obtain inside|ok:=(test x ht).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hn)
      · exact (ne (pE inside)).elim
      · exact ok
    · intro hit
      have hu:=subset hit
      have ht:=(Finset.mem_sdiff.mp hu).1
      exact Finset.mem_inter.mpr ⟨hu,(SimpleGraph.mem_neighborFinset _ _ _).mpr ((test x ht).mpr (Or.inr hit))⟩
  have cnt:=(Finset.card_le_card cover).trans Finset.card_image_le
  simpa only [Finset.card_powerset,U,Finset.card_sdiff_of_subset eT] using cnt

/-- A red s-clique in a shattered pool gives an exponential lower
bound at the actual smaller off-diagonal Ramsey threshold. -/
theorem red_clique_shattered_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T E : Finset V) {s k : ℕ} (hsk : s≤k) (eT : E⊆T)
    (sh : (S.image (fun v => (G.neighborFinset v : Finset _))).Shatters T) (cl : G.IsNClique s E)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) :
    2^(T.card-s)≤SimpleGraph.classicalRamsey (k-s) k-1 := by
  have h:=shattered_fiber_card G S T E E sh eT (fun _ hx=>hx)
  rw [cl.card_eq] at h
  apply h.trans
  have sub : pinFiber G S E E⊆commonFinset G E := by
    intro v hv
    have eqn:=(Finset.mem_filter.mp hv).2
    apply (mem_commonFinset G E v).mpr
    intro x hx
    have z : x∈E∩G.neighborFinset v:=eqn ▸ hx
    exact ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp z).2).symm
  apply (Finset.card_le_card sub).trans
  exact clique_common_bound G hsk red blue E
    ((mem_cliquesIn G Finset.univ E s).mpr ⟨Finset.subset_univ _,cl⟩)

/-- Rows with all blue marks supply the same bound up to the s vertices
of the pin clique itself, where the open-neighborhood diagonal differs. -/
theorem blue_clique_shattered_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T E : Finset V) {s k : ℕ} (hsk : s≤k) (eT : E⊆T)
    (sh : (S.image (fun v => (G.neighborFinset v : Finset _))).Shatters T) (cl : Gᶜ.IsNClique s E)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) :
    2^(T.card-s)≤SimpleGraph.classicalRamsey (k-s) k-1+s := by
  have h:=shattered_fiber_card G S T E ∅ sh eT (Finset.empty_subset _)
  rw [cl.card_eq] at h
  have sub : pinFiber G S E ∅⊆commonFinset Gᶜ E∪E := by
    intro v hv
    by_cases inside : v∈E
    · exact Finset.mem_union_right _ inside
    apply Finset.mem_union_left
    apply (mem_commonFinset Gᶜ E v).mpr
    intro x hx
    refine ⟨fun eq=>inside (eq ▸ hx),?_⟩
    intro edge
    have inter : x∈E∩G.neighborFinset v :=
      Finset.mem_inter.mpr ⟨hx,(SimpleGraph.mem_neighborFinset _ _ _).mpr edge.symm⟩
    rw [(Finset.mem_filter.mp hv).2] at inter
    exact Finset.notMem_empty _ inter
  have cap:=clique_common_bound Gᶜ hsk blue (by simpa only [compl_compl] using red) E
    ((mem_cliquesIn Gᶜ Finset.univ E s).mpr ⟨Finset.subset_univ _,cl⟩)
  have bound:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [cl.card_eq] at bound
  omega

/-- For any shattered pool of size at least R(s,s), the native Ramsey
theorem chooses the pin color, so the estimate is unconditional. -/
theorem shattered_offdiag_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) {s k : ℕ} (hsk : s≤k)
    (large : SimpleGraph.diagonalRamsey s≤T.card)
    (sh : (S.image (fun v => (G.neighborFinset v : Finset _))).Shatters T) (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) :
    2^(T.card-s)≤SimpleGraph.classicalRamsey (k-s) k-1+s := by
  rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G s s T large with
    ⟨E,eT,cl⟩|⟨E,eT,cl⟩
  · exact (red_clique_shattered_bound G S T E hsk eT sh cl red blue).trans (Nat.le_add_right _ _)
  · exact blue_clique_shattered_bound G S T E hsk eT sh cl red blue

end Erdos77RowBalls

#print axioms Erdos77RowBalls.shattered_fiber_card
#print axioms Erdos77RowBalls.red_clique_shattered_bound
#print axioms Erdos77RowBalls.blue_clique_shattered_bound
#print axioms Erdos77RowBalls.shattered_offdiag_bound
