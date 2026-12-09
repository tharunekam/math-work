import Mathlib
import PrefixPilotCore

namespace WilsonPrefixKernel

/-- Every merge fuel preserves every input entry, including fuel exhaustion. -/
theorem mem_mergeFuel (fuel : ℕ) (xs ys : List ℕ) (z : ℕ) :
    z ∈ mergeFuel fuel xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  induction fuel generalizing xs ys with
  | zero => simp only [mergeFuel, List.mem_append]
  | succ fuel ih =>
    cases xs with
    | nil => simp [mergeFuel]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeFuel]
      | cons y ys =>
        simp only [mergeFuel]
        split
        · simp only [List.mem_cons, ih, or_assoc]
        · simp only [List.mem_cons, ih, or_left_comm, or_assoc]

/-- Sorting fuel affects traversal order only. Every original entry remains present. -/
theorem mem_sortFuel (fuel : ℕ) (xs : List ℕ) (z : ℕ) :
    z ∈ sortFuel fuel xs ↔ z ∈ xs := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ fuel ih =>
    simp only [sortFuel]
    split
    · rfl
    · rw [mem_mergeFuel, ih, ih, ← List.mem_append, List.take_append_drop]

#print axioms mem_mergeFuel
#print axioms mem_sortFuel
end WilsonPrefixKernel
#print "W9061635_GENERIC_AUDIT_f5f40dfd3f9a742c1251da7bd13ee5a1"
#print axioms _root_.WilsonPrefixKernel.mem_mergeFuel
#print axioms _root_.WilsonPrefixKernel.mem_sortFuel
