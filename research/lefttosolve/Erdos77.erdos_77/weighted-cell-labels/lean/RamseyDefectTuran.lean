import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! The integral independence-number estimate obtained by applying Turán's
theorem to the complement. All edge counts are for unordered, loopless edges. -/

namespace Erdos77WeightedCells

open SimpleGraph Finset

theorem twice_choose_two_plus (n : ℕ) : 2*n.choose 2+n = n^2 := by
  cases n with
  | zero => decide
  | succ j =>
    have id := Nat.add_one_mul_choose_eq j 1
    rw [Nat.choose_one_right] at id
    nlinarith only [id]

theorem complement_edge_partition {V : Type*} [Fintype V] [DecidableEq V]
    (D : SimpleGraph V) [DecidableRel D.Adj] :
    D.edgeFinset.card + Dᶜ.edgeFinset.card = (Fintype.card V).choose 2 := by
  classical
  have dis : Disjoint D.edgeFinset Dᶜ.edgeFinset :=
    SimpleGraph.disjoint_edgeFinset.mpr disjoint_compl_right
  have full : (D ⊔ Dᶜ).edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, sup_compl_eq_top]
  calc
    _ = (D.edgeFinset ∪ Dᶜ.edgeFinset).card := (Finset.card_union_of_disjoint dis).symm
    _ = (D ⊔ Dᶜ).edgeFinset.card := by rw [SimpleGraph.edgeFinset_sup]
    _ = _ := by rw [full, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]

theorem independence_edge_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : SimpleGraph V) [DecidableRel D.Adj] :
    (Fintype.card V)^2 ≤ D.indepNum*(2*D.edgeFinset.card+Fintype.card V) := by
  classical
  let n := Fintype.card V
  let r := D.indepNum
  let e := D.edgeFinset.card
  let f := Dᶜ.edgeFinset.card
  have positive : 0 < r := by
    let v : V := Classical.choice inferInstance
    have one : D.IsIndepSet (({v} : Finset V) : Set V) := by
      intro x hx y hy ne
      have xx := Finset.mem_singleton.mp (show x ∈ ({v} : Finset V) from hx)
      have yy := Finset.mem_singleton.mp (show y ∈ ({v} : Finset V) from hy)
      exact (ne (xx.trans yy.symm)).elim
    have bound := one.card_le_indepNum
    simp only [Finset.card_singleton] at bound
    change 0 < D.indepNum
    omega
  have free : Dᶜ.CliqueFree (r+1) := by
    intro S hit
    have independent : D.IsNIndepSet (r+1) S := by
      simpa only [SimpleGraph.isNClique_compl] using hit
    have bound := independent.isIndepSet.card_le_indepNum
    rw [hit.card_eq] at bound
    exact (Nat.not_succ_le_self r) bound
  obtain ⟨H, hd, maximum⟩ := SimpleGraph.exists_isTuranMaximal (V:=V) positive
  let _ := hd
  have extremal : Dᶜ.edgeFinset.card ≤ H.edgeFinset.card := maximum.2 free
  have shape := (SimpleGraph.isTuranMaximal_iff_nonempty_iso_turanGraph positive).mp maximum
  rw [shape.some.card_edgeFinset_eq] at extremal
  have cap : 2*r*f ≤ (r-1)*n^2 :=
    (Nat.mul_le_mul_left (2*r) extremal).trans SimpleGraph.mul_card_edgeFinset_turanGraph_le
  have count : e+f = n.choose 2 := complement_edge_partition D
  have mass : 2*(e+f)+n = n^2 := by rw [count]; exact twice_choose_two_plus n
  have assemble : n^2+(r-1)*n^2 ≤ r*(2*e+n)+(r-1)*n^2 := by
    calc
      _ = (1+(r-1))*n^2 := by rw [add_mul,one_mul]
      _ = r*n^2 := by rw [show 1+(r-1)=r by omega]
      _ = r*(2*(e+f)+n) := by rw [mass]
      _ = r*(2*e+n)+2*r*f := by ring
      _ ≤ _ := Nat.add_le_add_left cap _
  exact Nat.le_of_add_le_add_right assemble

end Erdos77WeightedCells

#print axioms Erdos77WeightedCells.twice_choose_two_plus
#print axioms Erdos77WeightedCells.complement_edge_partition
#print axioms Erdos77WeightedCells.independence_edge_bound
