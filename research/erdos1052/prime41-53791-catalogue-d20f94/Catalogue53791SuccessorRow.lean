import Catalogue53791Exclusion

namespace Erdos1052.Catalogue53791.WitnessData
open Erdos1052.Catalogue53791

set_option maxRecDepth 10000

structure SuccessorRow where
  p : Nat
  a : Nat
  b : Nat
  children : List Nat

def valid (ps : List Nat) (r : SuccessorRow) : Prop :=
  18128 < r.p ∧ 0 < r.a ∧ r.children.Pairwise (· < ·) ∧
  (∀ q ∈ r.children, 1303 ≤ q ∧ q < r.p ∧ q ∈ ps) ∧
  r.p+1 = 2^r.a * 41^r.b * r.children.prod

def validB (ps : List Nat) (r : SuccessorRow) : Bool :=
  decide (18128 < r.p ∧ 0 < r.a ∧ r.children.Pairwise (· < ·) ∧
    r.p+1 = 2^r.a * 41^r.b * r.children.prod) &&
  r.children.all (fun q => decide (1303 ≤ q ∧ q < r.p) && ps.contains q)

theorem row_sound {ps : List Nat} {r : SuccessorRow} (h : validB ps r = true) : valid ps r := by
  unfold validB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨static, children⟩ := h
  obtain ⟨size, a, sorted, product⟩ := of_decide_eq_true static
  refine ⟨size,a,sorted,?_,product⟩
  intro q hq
  have child := List.all_eq_true.mp children q hq
  simp only [Bool.and_eq_true] at child
  obtain ⟨bound,mem⟩ := child
  exact ⟨(of_decide_eq_true bound).1,(of_decide_eq_true bound).2,List.contains_iff_mem.mp mem⟩

end Erdos1052.Catalogue53791.WitnessData
