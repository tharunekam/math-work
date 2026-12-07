import Sparse33Catalogue

namespace Erdos142Interval90.SparseMidpoint

set_option maxRecDepth 262144
set_option maxHeartbeats 0

theorem cap33 {s : Nat → Bool} (free : Free s 33) : (List.range 33).countP s ≤ 19 := by
  by_cases large : 19 ≤ (List.range 33).countP s
  · obtain ⟨w, member, known⟩ := catalogue free large
    simp only [words33,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact bounded_on_mask (mask := 7350354871) free known (by decide +kernel) (by decide +kernel)
    · exact bounded_on_mask (mask := 7365648823) free known (by decide +kernel) (by decide +kernel)
    · exact bounded_on_mask (mask := 7969628599) free known (by decide +kernel) (by decide +kernel)
    · exact bounded_on_mask (mask := 7970144695) free known (by decide +kernel) (by decide +kernel)
    · exact bounded_on_mask (mask := 7970144731) free known (by decide +kernel) (by decide +kernel)
    · exact bounded_on_mask (mask := 7977791707) free known (by decide +kernel) (by decide +kernel)
  · omega

theorem sparse_half_candidates {s : Nat → Bool} (free : Free s 45)
    (large : 21 ≤ (List.range 45).countP s) (sparse : (List.range 12).countP s ≤ 2) :
    Known s 45 30169697579521 ∨ Known s 45 32677034834176 := by
  have split := count_split s 12 33
  have high : 19 ≤ (List.range 33).countP (fun i => s (12+i)) := by omega
  obtain ⟨w,member,sub⟩ := catalogue (free_offset free 12 33 (by decide)) high
  have known : Known s 45 (w <<< 12) := known_offset sub (by decide)
  simp only [words33,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · have small := bounded_on_mask (mask := 30107053551617) (k := 20) free known (by decide +kernel) (by decide +kernel)
    omega
  · left
    have maskFits : cut 45 (7365648823 <<< 12) [] 30169697579521 = true := by decide +kernel
    have forceA : s 0 = true := forced_on_mask free known maskFits (by omega : 20 < _) (by decide +kernel)
    have forceB : s 9 = true := forced_on_mask free known maskFits (by omega : 20 < _) (by decide +kernel)
    exact extend_known (extend_known known (by decide) forceA) (by decide) forceB
  · have small := bounded_on_mask (mask := 32643598741504) (k := 20) free known (by decide +kernel) (by decide +kernel)
    omega
  · have small := bounded_on_mask (mask := 32645712670720) (k := 20) free known (by decide +kernel) (by decide +kernel)
    omega
  · have small := bounded_on_mask (mask := 32645712820224) (k := 20) free known (by decide +kernel) (by decide +kernel)
    omega
  · right
    have maskFits : cut 45 (7977791707 <<< 12) [] 32677034834176 = true := by decide +kernel
    have forceA : s 8 = true := forced_on_mask free known maskFits (by omega : 20 < _) (by decide +kernel)
    have forceB : s 11 = true := forced_on_mask free known maskFits (by omega : 20 < _) (by decide +kernel)
    exact extend_known (extend_known known (by decide) forceA) (by decide) forceB

#print axioms cap33
#print axioms sparse_half_candidates
end Erdos142Interval90.SparseMidpoint
