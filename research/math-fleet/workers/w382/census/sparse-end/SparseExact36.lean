import SparsePair
import SparseRight0
import SparseRight1
import DenseWindowWitness
import Orientation

namespace Erdos142Interval90.SparseExact36
open FourTermInterval Erdos142Interval90.Orientation

theorem left {s : Nat → Bool} (free : Free s 90) (size : count s 0 45 = 21)
    (sparse : count s 0 12 ≤ 2) : count s 0 90 ≤ 36 := by
  have right : count s 45 45 ≤ 15 := by
    rcases SparsePair.classified free size sparse with a | b
    · exact SparseRight.limit0 free a
    · exact SparseRight.limit1 free b
  have total : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  omega

theorem sparse_ends {s : Nat → Bool} (free : Free s 90)
    (ends : (count s 0 45 = 21 ∧ count s 0 12 ≤ 2) ∨
            (count s 45 45 = 21 ∧ count s 78 12 ≤ 2)) : count s 0 90 ≤ 36 := by
  rcases ends with h | h
  · exact left free h.1 h.2
  · have size : count (reflect 90 s) 0 45 = count s 45 45 :=
      count_reflect s 90 0 45 (by decide)
    have edge : count (reflect 90 s) 0 12 = count s 78 12 :=
      count_reflect s 90 0 12 (by decide)
    have all : count (reflect 90 s) 0 90 = count s 0 90 :=
      count_reflect s 90 0 90 (by decide)
    rw [← all]
    exact left (free_reflect free) (size.trans h.1) (edge ▸ h.2)

theorem attained : ∃ s : Nat → Bool, Free s 90 ∧ count s 0 45 = 21 ∧
    count s 0 12 ≤ 2 ∧ count s 0 90 = 36 := by
  obtain ⟨s,free,_,edge,size,_,total⟩ := DenseWindowWitness.sparse_witness_0
  exact ⟨s,free,size,Nat.le_of_eq edge,total⟩

#print axioms sparse_ends
#print axioms attained
end Erdos142Interval90.SparseExact36
