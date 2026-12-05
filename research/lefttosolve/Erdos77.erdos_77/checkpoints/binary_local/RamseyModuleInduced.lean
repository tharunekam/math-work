import RamseyModuleReplacement

namespace Erdos77Modules

/-- A module in the ordinary, unpartitioned vertex type. A vertex outside the
module makes the same adjacency choice to all of its members. -/
def IsModule {X : Type*} (A : SimpleGraph X) (M : Finset X) : Prop :=
  ∀v,v∉M→∀a∈M,∀b∈M,A.Adj v a↔A.Adj v b

/-- An actual induced subgraph on any homogeneous finset of a Ramsey-critical
graph has the largest possible order at its own two clique numbers. -/
theorem induced_module_is_critical {X : Type*} [Fintype X] (A : SimpleGraph X)
    (M : Finset X) (hom : IsModule A M) {k l : ℕ}
    (critical : SimpleGraph.classicalRamsey k l≤Fintype.card X+1)
    (red : A.CliqueFree k) (blue : Aᶜ.CliqueFree l) :
    let H:=A.induce (M : Set X)
    SimpleGraph.classicalRamsey (H.cliqueNum+1) (Hᶜ.cliqueNum+1)=M.card+1 :=by
  classical
  let V:={x : X // x∉M}
  let W:=↥M
  let G:=A.induce {x | x∉M}
  let H:=A.induce (M : Set X)
  let touch : V→Prop:=fun v=>∃a : W,A.Adj v.1 a.1
  let paste : V⊕W→X:=Sum.elim Subtype.val Subtype.val
  have inj : Function.Injective paste:=by
    rintro (a|a) (b|b) eqn
    · exact congrArg Sum.inl (Subtype.ext eqn)
    · change a.1=b.1 at eqn
      exact (a.property (eqn.symm ▸ b.property)).elim
    · change a.1=b.1 at eqn
      exact (b.property (eqn ▸ a.property)).elim
    · exact congrArg Sum.inr (Subtype.ext eqn)
  have onto : Function.Surjective paste:=by
    intro a
    by_cases ha:a∈M
    · exact ⟨.inr ⟨a,ha⟩,rfl⟩
    · exact ⟨.inl ⟨a,ha⟩,rfl⟩
  have cross (v : V) (a : W) : A.Adj v.1 a.1↔touch v:=by
    refine ⟨fun h=>⟨a,h⟩,?_⟩
    rintro ⟨b,hb⟩
    exact (hom v.1 v.2 b.1 b.2 a.1 a.2).mp hb
  let emb : attach G H touch ↪g A := {
    toFun := paste
    inj' := inj
    map_rel_iff' := by
      rintro (a|a) (b|b)
      · rfl
      · exact cross a b
      · exact (A.adj_comm a.1 b.1).trans (cross b a)
      · rfl }
  have card:=Fintype.card_congr (Equiv.ofBijective paste ⟨inj,onto⟩)
  rw [Fintype.card_sum] at card
  have size : SimpleGraph.classicalRamsey k l≤Fintype.card V+Fintype.card W+1:=by
    rwa [card]
  have r:=(SimpleGraph.CliqueFree.comap emb.isContained red)
  have b:=(SimpleGraph.CliqueFree.comap (SimpleGraph.Embedding.complEquiv emb).isContained blue)
  have bound:=module_is_critical G H touch size r b
  have cardW : Fintype.card W=M.card:=Fintype.card_of_finset' M (fun _=>Iff.rfl)
  change SimpleGraph.classicalRamsey (H.cliqueNum+1) (Hᶜ.cliqueNum+1)=M.card+1
  rw [←cardW]
  exact bound

end Erdos77Modules

#print axioms Erdos77Modules.induced_module_is_critical
