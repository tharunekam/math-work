import Support
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Erdos77SplitTrace

open Finset SimpleGraph

private theorem largestInside {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    ∃ P ⊆ S,G.IsClique (P : Set V) ∧
      ∀ Q ⊆ S,G.IsClique (Q : Set V) → Q.card≤P.card := by
  classical
  let family := S.powerset.filter (fun P => G.IsClique (P : Set V))
  have hn : family.Nonempty := ⟨∅,by simp [family]⟩
  obtain ⟨P,hP,best⟩ := Finset.exists_max_image family Finset.card hn
  have hp := Finset.mem_filter.mp hP
  refine ⟨P,Finset.mem_powerset.mp hp.1,hp.2,?_⟩
  intro Q hQ clique
  exact best Q (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hQ,clique⟩)

open scoped Classical in
noncomputable def trace {V : Type*} (G : SimpleGraph V) (M : Finset V) (v : V) : Finset V :=
  M.filter (G.Adj v)

open scoped Classical in
noncomputable def cell {V : Type*} [Fintype V] (G : SimpleGraph V) (M S : Finset V) : Finset V :=
  (Finset.univ \ M).filter (fun v => trace G M v=S)

/-- Both sides of one cut in an old avoiding set constrain the size of
the corresponding outside class in the larger avoiding graph. -/
theorem trace_cell_constraints {V : Type*} [Fintype V] (G : SimpleGraph V) (M S : Finset V)
    (hS : S⊆M) (k l : ℕ) (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (l+1))
    (oldR : ∀ P ⊆ M,¬G.IsNClique k P) (oldB : ∀ P ⊆ M,¬Gᶜ.IsNClique l P) :
    ∃ a b : ℕ,a<k ∧ b<l ∧
      M.card+2 ≤ classicalRamsey (a+1) l + classicalRamsey k (b+1) ∧
      (cell G M S).card < classicalRamsey (k+1-a) (l+1-b) := by
  classical
  let U := M \ S
  obtain ⟨P,hP,rP,maxP⟩ := largestInside G S
  obtain ⟨Q,hQ,bQ,maxQ⟩ := largestInside Gᶜ U
  have hU : U⊆M := Finset.sdiff_subset
  have sizeS : S.card<classicalRamsey (P.card+1) l := by
    by_contra! large
    rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G (P.card+1) l S large with
      ⟨C,hC,redC⟩|⟨C,hC,blueC⟩
    · have cap := maxP C hC redC.isClique
      have size := redC.card_eq
      omega
    · exact oldB C (hC.trans hS) blueC
  have sizeU : U.card<classicalRamsey k (Q.card+1) := by
    by_contra! large
    rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G k (Q.card+1) U large with
      ⟨C,hC,redC⟩|⟨C,hC,blueC⟩
    · exact oldR C (hC.trans hU) redC
    · have cap := maxQ C hC blueC.isClique
      have size := blueC.card_eq
      omega
  have sizes : U.card+S.card=M.card := by
    rw [show U.card=M.card-S.card from Finset.card_sdiff_of_subset hS]
    exact Nat.sub_add_cancel (Finset.card_le_card hS)
  have ap : P.card<k := by
    by_contra! ge
    obtain ⟨A,hA,size⟩ := Finset.exists_subset_card_eq ge
    exact oldR A (hA.trans (hP.trans hS)) ⟨fun x hx y hy ne => rP (hA hx) (hA hy) ne,size⟩
  have bq : Q.card<l := by
    by_contra! ge
    obtain ⟨A,hA,size⟩ := Finset.exists_subset_card_eq ge
    exact oldB A (hA.trans (hQ.trans hU)) ⟨fun x hx y hy ne => bQ (hA hx) (hA hy) ne,size⟩
  refine ⟨P.card,Q.card,ap,bq,by omega,?_⟩
  have rcross (x : V) (hx : x∈P) (v : V) (hv : v∈cell G M S) : G.Adj x v := by
    have eq : trace G M v=S := (Finset.mem_filter.mp hv).2
    have mem : x∈trace G M v := eq.symm ▸ hP hx
    exact (Finset.mem_filter.mp mem).2.symm
  have bcross (x : V) (hx : x∈Q) (v : V) (hv : v∈cell G M S) : Gᶜ.Adj x v := by
    have cut := Finset.mem_sdiff.mp (hQ hx)
    have info := Finset.mem_filter.mp hv
    have outside := (Finset.mem_sdiff.mp info.1).2
    refine ⟨fun eq => outside (eq ▸ cut.1),?_⟩
    intro h
    have mem : x∈trace G M v := Finset.mem_filter.mpr ⟨cut.1,h.symm⟩
    exact cut.2 (info.2 ▸ mem)
  by_contra! large
  rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G
    (k+1-P.card) (l+1-Q.card) (cell G M S) large with ⟨C,hC,redC⟩|⟨C,hC,blueC⟩
  · exact Erdos77Common.no_clique_subset_common
      (red.mono (show k+1≤P.card+(k+1-P.card) by omega)) (show G.IsNClique P.card P from ⟨rP,rfl⟩)
      rcross C hC redC
  · exact Erdos77Common.no_clique_subset_common
      (blue.mono (show l+1≤Q.card+(l+1-Q.card) by omega)) (show Gᶜ.IsNClique Q.card Q from ⟨bQ,rfl⟩)
      bcross C hC blueC

open scoped Classical in
/-- If every residual order allowed by the old-size inequality is at
most D+1, at least the indicated number of distinct outside traces
are required. This applies to any old avoiding subset, not just a module. -/
theorem trace_diversity_budget {V : Type*} [Fintype V] (G : SimpleGraph V) (M : Finset V)
    (k l D : ℕ) (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (l+1))
    (oldR : ∀ P ⊆ M,¬G.IsNClique k P) (oldB : ∀ P ⊆ M,¬Gᶜ.IsNClique l P)
    (residual : ∀ a b : ℕ,a<k → b<l → M.card+2≤classicalRamsey (a+1) l + classicalRamsey k (b+1) →
      classicalRamsey (k+1-a) (l+1-b)≤D+1) :
    let outside := Finset.univ \ M
    outside.card ≤ (outside.image (trace G M)).card*D := by
  classical
  let O := Finset.univ \ M
  change O.card≤(O.image (trace G M)).card*D
  have per (S : Finset V) (hit : S∈O.image (trace G M)) : (cell G M S).card≤D := by
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hit
    have sub : trace G M v⊆M := Finset.filter_subset _ _
    obtain ⟨a,b,ak,bl,old,cap⟩ := trace_cell_constraints G M (trace G M v) sub k l red blue oldR oldB
    have lim := residual a b ak bl old
    omega
  calc
    O.card = ∑ S∈O.image (trace G M),(cell G M S).card := Finset.card_eq_sum_card_image _ _
    _ ≤ ∑ _S∈O.image (trace G M),D := Finset.sum_le_sum per
    _ = (O.image (trace G M)).card*D := by simp

end Erdos77SplitTrace

#print axioms Erdos77SplitTrace.trace_cell_constraints
#print axioms Erdos77SplitTrace.trace_diversity_budget
