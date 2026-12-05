import BoundedFactors
import PackingBudget

/-! Edge-disjoint spanning perfect matchings in near-extremal quadrilateral-free graphs. -/
namespace Ramsey552.FactorPacking
open SimpleGraph
open scoped BigOperators

/-- One can successively remove j spanning one-factors as long as the
square-root deficit stays below the explicit cut threshold. -/
theorem packing {V : Type} [Fintype V] [DecidableEq V] (order : Fintype.card V % 2 = 0)
    (j : Nat) {c d : Nat} (budget : PackingBudget.permits c d j)
    (G : SimpleGraph V) [DecidableRel G.Adj] (free : ¬(cycleGraph 4).IsContained G)
    (near : Fintype.card V≤(d+c)^2) (lower : ∀ v, d≤G.degree v) :
    ∃ factors : List (SimpleGraph V), factors.length=j ∧
      (∀ F∈factors, F≤G ∧ ∀ [DecidableRel F.Adj] (v : V), F.degree v=1) ∧
      factors.Pairwise Disjoint := by
  classical
  induction j generalizing c d G with
  | zero => exact ⟨[],rfl,by simp,by simp⟩
  | succ j ih =>
    obtain ⟨scale,remaining⟩ := PackingBudget.step budget
    have mix : (4*1+2)+(3*(2*1+1)+1)*(c+(4*1+2))≤d := by omega
    have even : (∑ _v : V, (1:Nat))%2=0 := by simpa using order
    obtain ⟨F,sub,one⟩ := BoundedFactors.prescribed G free lower near scale mix
      (fun _ => 1) (by simp) (by simp) even
    let H := G \ F
    have sub' : H≤G := sdiff_le
    have lower' (v : V) : d-1≤H.degree v := by
      have inc : F.neighborFinset v ⊆ G.neighborFinset v := by
        intro w h
        exact (G.mem_neighborFinset _ _).mpr (sub ((F.mem_neighborFinset _ _).mp h))
      change d-1≤((G \ F).neighborFinset v).card
      rw [SimpleGraph.neighborFinset_sdiff,Finset.card_sdiff_of_subset inc,
        G.card_neighborFinset_eq_degree,F.card_neighborFinset_eq_degree,one v]
      exact Nat.sub_le_sub_right (lower v) 1
    have near' : Fintype.card V≤((d-1)+(c+1))^2 := by
      rwa [show d-1+(c+1)=d+c by omega]
    obtain ⟨tail,len,each,pair⟩ := ih (c:=c+1) (d:=d-1) remaining H
      (fun copy => free (copy.trans (IsContained.of_le sub'))) near' lower'
    refine ⟨F::tail,by simp [len],?_,List.pairwise_cons.mpr ⟨?_,pair⟩⟩
    · intro X member
      rcases List.mem_cons.mp member with rfl|rest
      · refine ⟨sub,?_⟩
        intro inst v
        exact one v
      · exact ⟨(each X rest).1.trans sub',(each X rest).2⟩
    · intro X member
      rw [disjoint_iff_inf_le]
      intro v w edge
      have keep := (each X member).1 edge.2
      exact ((SimpleGraph.sdiff_adj G F v w).mp keep).2 edge.1

/-- The displayed integer lower bound on the number of perfect matchings
applies to every even-order host with the stated minimum degree. -/
theorem count {V : Type} [Fintype V] [DecidableEq V] (order : Fintype.card V%2=0)
    {c d : Nat} (G : SimpleGraph V) [DecidableRel G.Adj]
    (free : ¬(cycleGraph 4).IsContained G) (near : Fintype.card V≤(d+c)^2)
    (lower : ∀ v, d≤G.degree v) :
    ∃ factors : List (SimpleGraph V), factors.length=(d+45-45*c-240)/46 ∧
      (∀ F∈factors, F≤G ∧ ∀ [DecidableRel F.Adj] (v : V), F.degree v=1) ∧
      factors.Pairwise Disjoint := by
  exact packing order _ (PackingBudget.maximal c d).1 G free near lower

#print axioms packing
#print axioms count
end Ramsey552.FactorPacking
