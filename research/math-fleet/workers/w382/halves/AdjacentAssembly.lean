import AdjacentBase

namespace Erdos142Interval90.AdjacentHalves
open FourTermInterval FourTermInterval.AffineCover FourTermInterval.Extrema

def Family (words : List Nat) : Prop :=
  ∀ {s : Nat → Bool}, BankSound bounds → Free s 90 → mask s 0 45 ∈ words → count s 0 90 ≤ 40

theorem union {a b : List Nat} (left : Family a) (right : Family b) : Family (a++b) := by
  intro s bs free member
  rcases List.mem_append.mp member with h | h
  · exact left bs free h
  · exact right bs free h

#print axioms union
end Erdos142Interval90.AdjacentHalves
