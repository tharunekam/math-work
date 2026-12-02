import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/- Finite witness for OEIS A399743 at n = 147. The explicit sign sets
   attain the conjectured 51-term allowance for this row. Fast binomial
   evaluation follows Fib743.initial_and_selected_checked from canonical
   reductions/oeis-a399743.R1.lean (PR 36770). -/
namespace A399743Row147
open Finset

def quickChoose (n k : Nat) : Nat :=
  Nat.rec 1 (fun j prev => prev * (n-j) / (j+1)) k

theorem quickChoose_eq (n k : Nat) : quickChoose n k = n.choose k := by
  induction k with
  | zero => simp [quickChoose]
  | succ k ih =>
    change quickChoose n k * (n-k) / (k+1) = _
    rw [ih, ← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos _)

def code147 : Nat := 2692253567216499348620001131633761123897964468732821

def weight147 (k : Nat) : Int := ((code147 / 5^k % 5 : Nat) : Int) - 2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem row147_certificate :
    (∀ i : Fin 74, (weight147 i).natAbs ≤ 2) ∧
    (∑ i ∈ range 74, weight147 i * ((147 : Nat).choose i : Int)) = (Nat.fib 147 : Int) ∧
    (∑ i ∈ range 74, (weight147 i).natAbs) = 51 := by
  have h :
      (∀ i : Fin 74, (weight147 i).natAbs ≤ 2) ∧
      (∑ i ∈ range 74, weight147 i * (quickChoose 147 i : Int)) =
        (Nat.fastFib 147 : Int) ∧
      (∑ i ∈ range 74, (weight147 i).natAbs) = 51 := by
    decide +kernel
  simpa only [quickChoose_eq, Nat.fastFib_eq] using h

#print axioms row147_certificate

def positive147 : Finset (Fin 148) := {1,5,6,7,8,15,18,21,24,25,32,33,37,43,49,60,66,69,71,78,104,110,139,140,142,146}
def negative147 : Finset (Fin 148) := {0,10,17,22,23,26,34,36,39,46,47,52,56,61,62,63,64,65,67,68,80,100,101,108,130}

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 2000000 in
theorem row147_explicit :
    ∃ positive negative : Finset (Fin 148),
      Disjoint positive negative ∧
      (∑ k ∈ positive, ((147 : Nat).choose k.val : Int)) -
        (∑ k ∈ negative, ((147 : Nat).choose k.val : Int)) = (Nat.fib 147 : Int) ∧
      positive.card + negative.card = 51 := by
  refine ⟨positive147, negative147, ?_, ?_, ?_⟩
  · decide +kernel
  · simp only [← quickChoose_eq, ← Nat.fastFib_eq]
    decide +kernel
  · decide +kernel

#print axioms row147_explicit

theorem row147_meets_conjectured_bound :
    ∃ positive negative : Finset (Fin (147 + 1)),
      Disjoint positive negative ∧
      (∑ k ∈ positive, ((147 : Nat).choose k.val : Int)) -
        (∑ k ∈ negative, ((147 : Nat).choose k.val : Int)) = (Nat.fib 147 : Int) ∧
      positive.card + negative.card ≤ (147 + 2) / 3 + 2 := by
  obtain ⟨positive, negative, hdis, hsum, hcard⟩ := row147_explicit
  exact ⟨positive, negative, hdis, hsum, hcard.le⟩

#print axioms row147_meets_conjectured_bound

end A399743Row147
