import SimpleFour
import TuranComparison
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! The internal directed count is twice Mathlib's ordinary number of edges. -/
namespace Ramsey552.SimpleEdgeCount
open EdgePentagons RegularOrders SimpleFour
open scoped BigOperators

private theorem total_sum (n : Nat) (f : Nat→Int) :
    CutIncidence.total n f=∑ i : Fin n,f i.val := by
  induction n with
  | zero => simp [CutIncidence.total]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simpa only [CutIncidence.total,ih,Fin.val_castSucc,Fin.val_last]

theorem sumF_mathlib {n : Nat} (f : Fin n→Int) : HostDeletion.sumF f=∑ i,f i := by
  rw [HostDeletion.sumF,total_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [dif_pos i.isLt]

theorem degree_iff {n k : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (free : ¬LiteralFour.HasFour G.Adj) :
    Degree (ofSimple G free) k ↔ ∀ u,G.degree u=k := by
  classical
  constructor
  · intro regular u
    obtain ⟨f,inj,onto⟩ := regular u
    let phi : Fin k → G.neighborSet u := fun i => ⟨f i,(onto _).mpr ⟨i,rfl⟩⟩
    have bij : Function.Bijective phi := by
      constructor
      · intro i j eq;exact inj i j (congrArg Subtype.val eq)
      · intro y
        obtain ⟨i,eq⟩ := (onto y.val).mp y.property
        exact ⟨i,Subtype.ext eq⟩
    exact (G.card_neighborSet_eq_degree u).symm.trans
      ((Fintype.card_congr (Equiv.ofBijective phi bij)).symm.trans (Fintype.card_fin k))
  · intro deg u
    let e : G.neighborSet u ≃ Fin k :=
      Fintype.equivFinOfCardEq ((G.card_neighborSet_eq_degree u).trans (deg u))
    refine ⟨fun i => (e.symm i).val,fun i j eq => e.symm.injective (Subtype.ext eq),?_⟩
    intro y
    constructor
    · intro h
      let z : G.neighborSet u := ⟨y,h⟩
      exact ⟨e z,congrArg Subtype.val (e.symm_apply_apply z)⟩
    · rintro ⟨i,rfl⟩
      exact (e.symm i).property

theorem directed_eq_twice {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (free : ¬LiteralFour.HasFour G.Adj) :
    TuranComparison.directed (ofSimple G free) = 2*(G.edgeFinset.card : Int) := by
  classical
  have neighbors (u : Fin n) : HostDeletion.nbr (ofSimple G free) u id=(G.degree u : Int) := by
    rw [HostDeletion.nbr,sumF_mathlib]
    calc
      _ = ∑ v : Fin n, if G.Adj u v then (1 : Int) else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases edge : G.Adj u v <;> simp [HostDeletion.inc,ofSimple,LiteralFour.pack,edge]
      _ = _ := by
        rw [Finset.sum_boole,←G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree]
  unfold TuranComparison.directed HostDeletion.edges
  rw [sumF_mathlib]
  simp only [id_eq,neighbors]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

#print axioms degree_iff
#print axioms directed_eq_twice
end Ramsey552.SimpleEdgeCount
