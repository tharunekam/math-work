module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.List.Nat.Sum
public import Init.Omega
@[expose] public section

namespace Erdos41.MacroscopicComponentBounds

/-- A connected component with k two-pair records and e reused vertices
has at least k−1 edges. Its endpoint flux at a shift longer than D
forces equality, and bounds the number of its records. -/
theorem component_is_tree {k e D t : Nat} (hk : 0 < k) (ht : D < t)
    (connected : k ≤ e+1) (flux : k*t ≤ (2*k-e)*D) :
    e+1 = k ∧ k*(t-D) ≤ D := by
  have strict : k*D < k*t := Nat.mul_lt_mul_of_pos_left ht hk
  have sparse : e < k := by
    apply Classical.byContradiction
    intro h
    have hcount : 2*k-e ≤ k := by omega
    exact (Nat.not_lt_of_ge (Nat.le_trans flux (Nat.mul_le_mul_right D hcount))) strict
  have edgeCount : e+1 = k := by omega
  have boundary : 2*k-e = k+1 := by omega
  rw [boundary, Nat.add_mul, Nat.one_mul] at flux
  have decomp := Nat.sub_add_cancel (Nat.le_of_lt ht)
  have factor := congrArg (fun z => k*z) decomp
  simp only [Nat.mul_add] at factor
  exact ⟨edgeCount,by omega⟩

/-- Each k-node tree consumes 3k+1 distinct original vertices. -/
theorem component_weight {k h : Nat} (bounded : k ≤ h) :
    (3*h+1)*k ≤ h*(3*k+1) := by
  calc
    (3*h+1)*k = 3*(h*k)+k := by simp [Nat.add_mul, Nat.mul_assoc]
    _ ≤ 3*(h*k)+h := Nat.add_le_add_left bounded _
    _ = h*(3*k+1) := by simp [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- The exact staircase estimate on the total number of records follows
from a list of component sizes and its disjoint vertex budget. -/
theorem component_total (sizes : List Nat) (h N : Nat)
    (bounded : ∀ k, k ∈ sizes → k ≤ h)
    (budget : (sizes.map (fun k => 3*k+1)).sum ≤ N) :
    (3*h+1)*sizes.sum ≤ h*N := by
  have weigh (l : List Nat) (hl : ∀ k, k ∈ l → k ≤ h) :
      (3*h+1)*l.sum ≤ h*(l.map (fun k => 3*k+1)).sum := by
    induction l with
    | nil => simp
    | cons k ks ih =>
      have left := component_weight (hl k (.head _))
      have right := ih (fun a ha => hl a (List.Mem.tail _ ha))
      simpa only [List.sum_cons, List.map_cons, Nat.mul_add] using Nat.add_le_add left right
  exact Nat.le_trans (weigh sizes bounded) (Nat.mul_le_mul_left h budget)

end Erdos41.MacroscopicComponentBounds
#print axioms Erdos41.MacroscopicComponentBounds.component_is_tree
#print axioms Erdos41.MacroscopicComponentBounds.component_total
