import FourteenExceptions
import Seed6003255
import Seed6003259
import Seed7033703
import Seed7220461
import Seed7452855
import Seed7461431
import Seed7562603
import Seed7576119
import Seed7744743
import Seed7744749
import Seed7744967
import Seed7769799

namespace Erdos142Interval90.FourteenPrefixes
open FourTermInterval FourTermInterval.Extrema

theorem alternatives {s : Nat → Bool} (free : Free s 90) (size : count (evens s) 0 23 = 14) :
    count s 0 90 ≤ 39 ∨ StaysInside s winner := by
  have member := covered free size
  simp only [prefixes, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with front | front | front | front | front | front | front | front | front | front | front | front
  · exact Or.inl (WholeMask.Seed6003255.upper39 free front)
  · exact Or.inl (WholeMask.Seed6003259.upper39 free front)
  · exact Or.inl (WholeMask.Seed7033703.upper39 free front)
  · exact Or.inl (WholeMask.Seed7220461.upper39 free front)
  · exact Or.inl (WholeMask.Seed7452855.upper39 free front)
  · exact Or.inl (WholeMask.Seed7461431.upper39 free front)
  · exact WholeMask.Seed7562603.alternatives free front
  · exact Or.inl (WholeMask.Seed7576119.upper39 free front)
  · exact Or.inl (WholeMask.Seed7744743.upper39 free front)
  · exact Or.inl (WholeMask.Seed7744749.upper39 free front)
  · exact Or.inl (WholeMask.Seed7744967.upper39 free front)
  · exact Or.inl (WholeMask.Seed7769799.upper39 free front)

theorem upper40 {s : Nat → Bool} (free : Free s 90) (size : count (evens s) 0 23 = 14) :
    count s 0 90 ≤ 40 := by
  rcases alternatives free size with low | sub
  · omega
  · have bound := count_subset (s := s) (t := winner.testBit) 0 90
        (fun i _ hi selected => sub i (by omega) selected)
    exact Nat.le_trans bound (Nat.le_of_eq attained.2.2)

theorem equality_iff {s : Nat → Bool} (free : Free s 90) (size : count (evens s) 0 23 = 14) :
    count s 0 90 = 40 ↔ mask s 0 90 = winner := by
  constructor
  · intro high
    rcases alternatives free size with low | sub
    · omega
    · exact identify sub (by omega)
  · intro same
    have equal : count s 0 90 = count winner.testBit 0 90 := by
      apply FourTermInterval.GroupedMask.count_agree
      intro i _ hi
      have bit := mask_testBit s 0 90 i (by omega)
      rw [same, Nat.zero_add] at bit
      exact bit.symm
    exact equal.trans attained.2.2

end Erdos142Interval90.FourteenPrefixes
