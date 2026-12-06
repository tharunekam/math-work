import W51ForcedSparseSeed

namespace W51.ForcedSparseLedger

open W51.ForcedSparseSeed

structure Batch where
  period : Nat
  first : Nat
  count : Nat
  cap : Nat

def tested (b : Batch) := (List.range b.count).all fun i =>
  check b.period (b.first+i) b.cap 3 0 0

def allTested : List Batch → Bool
  | [] => true
  | b::bs => tested b && allTested bs

def covers (p z : Nat) : List Batch → Bool
  | [] => false
  | b::bs => decide (b.period=p ∧ b.first≤z ∧ z<b.first+b.count ∧ b.cap≤188) || covers p z bs

theorem append_tested (xs ys : List Batch) :
    allTested (xs++ys)=(allTested xs && allTested ys) := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append,allTested,ih,Bool.and_assoc]

theorem lookup (bs : List Batch) (p z : Nat) (passed : allTested bs=true) (found : covers p z bs=true) :
    ∃ cap, cap≤188 ∧ check p z cap 3 0 0=true := by
  induction bs with
  | nil => cases found
  | cons b bs ih =>
    obtain ⟨testedHere,rest⟩ := Bool.and_eq_true_iff.mp passed
    rcases Bool.or_eq_true_iff.mp found with here | later
    · obtain ⟨same,lo,hi,cap⟩ := of_decide_eq_true here
      have inside : z-b.first∈List.range b.count := List.mem_range.mpr (by omega)
      have hit := List.all_eq_true.mp testedHere (z-b.first) inside
      rw [show b.first+(z-b.first)=z by omega,same] at hit
      exact ⟨b.cap,cap,hit⟩
    · exact ih rest later

#print axioms append_tested
#print axioms lookup
end W51.ForcedSparseLedger
