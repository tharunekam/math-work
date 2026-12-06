import RamseyModuleScale

namespace Erdos77Modules

/-- A vertex distinguishes a set when two edges from it into the set
have different colors. -/
def Distinguishes {X : Type*} (A : SimpleGraph X) (v : X) (M : Finset X) : Prop :=
  ∃a∈M,∃b∈M,A.Adj v a ∧ ¬A.Adj v b

noncomputable def distinguishers {X : Type*} [Fintype X] (A : SimpleGraph X) (M : Finset X) :
    Finset X:=by
  classical
  exact (Finset.univ\M).filter (fun v=>Distinguishes A v M)

/-- In every critical graph and for every induced vertex subset, the number of
outside vertices that distinguish the subset covers its local Ramsey deficit.
The same number covers a second deficit involving the complementary external scales. -/
theorem every_subset_deficits {X : Type*} [Fintype X] (A : SimpleGraph X) (M : Finset X)
    {k l : ℕ} (critical : SimpleGraph.classicalRamsey k l≤Fintype.card X+1)
    (red : A.CliqueFree k) (blue : Aᶜ.CliqueFree l) :
    let H:=A.induce (M : Set X)
    let z:=(distinguishers A M).card
    SimpleGraph.classicalRamsey (H.cliqueNum+1) (Hᶜ.cliqueNum+1)≤M.card+z+1 ∧
      SimpleGraph.classicalRamsey k l+1≤M.card+z+
        SimpleGraph.classicalRamsey (k-H.cliqueNum) l+
        SimpleGraph.classicalRamsey (l-Hᶜ.cliqueNum) k :=by
  classical
  let O:=Finset.univ\M
  let T:=O.filter (fun v=>¬Distinguishes A v M)
  let D:=distinguishers A M
  let V:=↥T
  let W:=↥M
  let G:=A.induce (T : Set X)
  let H:=A.induce (M : Set X)
  let touch : V→Prop:=fun v=>∃a : W,A.Adj v.1 a.1
  let paste : V⊕W→X:=Sum.elim Subtype.val Subtype.val
  have outside (v : V) : v.1∉M:=(Finset.mem_sdiff.mp (Finset.mem_filter.mp v.2).1).2
  have inj : Function.Injective paste:=by
    rintro (a|a) (b|b) eqn
    · exact congrArg Sum.inl (Subtype.ext eqn)
    · change a.1=b.1 at eqn
      exact (outside a (eqn.symm ▸ b.2)).elim
    · change a.1=b.1 at eqn
      exact (outside b (eqn ▸ a.2)).elim
    · exact congrArg Sum.inr (Subtype.ext eqn)
  have cross (v : V) (a : W) : A.Adj v.1 a.1↔touch v:=by
    refine ⟨fun hit=>⟨a,hit⟩,?_⟩
    rintro ⟨b,hb⟩
    by_contra no
    exact (Finset.mem_filter.mp v.2).2 ⟨b,b.2,a,a.2,hb,no⟩
  let emb : attach G H touch ↪g A := {
    toFun := paste
    inj' := inj
    map_rel_iff' := by
      rintro (a|a) (b|b)
      · rfl
      · exact cross a b
      · exact (A.adj_comm a.1 b.1).trans (cross b a)
      · rfl }
  have split : D.card+T.card=O.card:=by
    change (O.filter (fun v=>Distinguishes A v M)).card+(O.filter (fun v=>¬Distinguishes A v M)).card=O.card
    rw [Finset.card_filter_add_card_filter_not]
  have remainder : O.card=Fintype.card X-M.card:=by
    dsimp only [O]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
  have mBound : M.card≤Fintype.card X:=Finset.card_le_univ M
  have all : Fintype.card X=T.card+M.card+D.card:=by omega
  have r:=SimpleGraph.CliqueFree.comap emb.isContained red
  have b:=SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.complEquiv emb).isContained blue
  have cv : Fintype.card V=T.card:=Fintype.card_of_finset' T (fun _=>Iff.rfl)
  have cw : Fintype.card W=M.card:=Fintype.card_of_finset' M (fun _=>Iff.rfl)
  have remaining_order : SimpleGraph.classicalRamsey k l≤Fintype.card V+Fintype.card W+D.card+1:=by
    rw [cv,cw]
    omega
  have internal:=module_order_deficit_le G H touch D.card remaining_order r b
  have external:=outside_order_bound G H touch r b
  have internal_bound : SimpleGraph.classicalRamsey (H.cliqueNum+1) (Hᶜ.cliqueNum+1)≤M.card+D.card+1 :=
    internal.trans_eq (congrArg (fun n : ℕ => n+D.card+1) cw)
  have external_bound : T.card+2≤SimpleGraph.classicalRamsey (k-H.cliqueNum) l+
      SimpleGraph.classicalRamsey (l-Hᶜ.cliqueNum) k :=
    (congrArg (fun n : ℕ => n+2) cv).symm.le.trans external
  change SimpleGraph.classicalRamsey (H.cliqueNum+1) (Hᶜ.cliqueNum+1)≤M.card+D.card+1 ∧
    SimpleGraph.classicalRamsey k l+1≤M.card+D.card+
      SimpleGraph.classicalRamsey (k-H.cliqueNum) l+SimpleGraph.classicalRamsey (l-Hᶜ.cliqueNum) k
  exact ⟨internal_bound,by omega⟩

end Erdos77Modules

#print axioms Erdos77Modules.every_subset_deficits
