import Sparse33Logic

namespace Erdos142Interval90.FourFronts
open Erdos142Interval90.SparseMidpoint
def HasFront (s : Nat → Bool) (p : Nat) : Prop := ∀ j < 12, s j = p.testBit j
def CanReach (p : Nat) : Prop :=
  ∃ s : Nat → Bool, Free s 45 ∧ 21 ≤ (List.range 45).countP s ∧ HasFront s p
def exceptions : List Nat := [3140,3208,3588,3712]
def omitted (p : Nat) := (List.range 12).filter (fun j => !p.testBit j)

theorem absent {s : Nat → Bool} {p : Nat} (front : HasFront s p) :
    ∀ j ∈ omitted p, s j = false := by
  intro j mem
  obtain ⟨inside,missing⟩ := List.mem_filter.mp mem
  rw [front j (List.mem_range.mp inside)]
  simpa using missing

end Erdos142Interval90.FourFronts
