import DirectGraft

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

namespace SevenHigh.AutomaticCutoff.PartitionedSibling
open SevenHigh.AutomaticCutoff.Direct
local abbrev selector := boundarySelector 16

theorem s5 : check selector [] 4 [47,43,41,37,31,19,11,7,5,23,137,547] 48 = true := by decide +kernel

theorem s10 : check selector [] 3 [61,43,41,37,31,19,11,7,5,23,137,547] 62 = true := by decide +kernel

theorem s13 : check selector [] 3 [47,41,37,31,19,11,7,5,23,137,547] 48 = true := by decide +kernel

theorem s16 : check selector [] 1 [61,41,37,31,19,11,7,5,23,137,547] 62 = true := by decide +kernel

theorem s22 : check selector [] 1 [127,73,61,47,43,37,31,19,11,7,5,23,137,547] 128 = true := by decide +kernel

theorem s23 : check selector [] 1 [83,61,47,43,37,31,19,11,7,5,23,137,547] 84 = true := by decide +kernel

theorem s24 : check selector [] 2 [73,47,43,37,31,19,11,7,5,23,137,547] 74 = true := by decide +kernel

theorem s26 : check selector [] 2 [61,43,37,31,19,11,7,5,23,137,547] 62 = true := by decide +kernel

theorem s29 : check selector [] 1 [71,43,37,31,19,11,7,5,23,137,547] 72 = true := by decide +kernel

private def holes17 : List (List Nat × Nat) := [([127,73,61,47,43,37,31,19,11,7,5,23,137,547], 128), ([83,61,47,43,37,31,19,11,7,5,23,137,547], 84), ([73,47,43,37,31,19,11,7,5,23,137,547], 74), ([61,43,37,31,19,11,7,5,23,137,547], 62), ([71,43,37,31,19,11,7,5,23,137,547], 72)]
private theorem local17 : check selector holes17 5 [43,37,31,19,11,7,5,23,137,547] 44 = true := by decide +kernel
theorem s17 : check selector [] 7 [43,37,31,19,11,7,5,23,137,547] 44 = true := by
  apply graft (extra := 2) (h := local17)
  intro h hh
  simp only [holes17, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl
  · exact more_fuel 1 s22
  · exact more_fuel 1 s23
  · exact s24
  · exact s26
  · exact more_fuel 1 s29

theorem s30 : check selector [] 4 [47,37,31,19,11,7,5,23,137,547] 48 = true := by decide +kernel

theorem s34 : check selector [] 2 [61,37,31,19,11,7,5,23,137,547] 62 = true := by decide +kernel

theorem s36 : check selector [] 1 [71,37,31,19,11,7,5,23,137,547] 72 = true := by decide +kernel

theorem s37 : check selector [] 3 [41,31,19,11,7,5,23,137,547] 42 = true := by decide +kernel

theorem s40 : check selector [] 3 [43,31,19,11,7,5,23,137,547] 44 = true := by decide +kernel

theorem s45 : check selector [] 1 [47,31,19,11,7,5,23,137,547] 48 = true := by decide +kernel

theorem s46 : check selector [] 3 [37,19,11,7,5,23,137,547] 38 = true := by decide +kernel

theorem s51 : check selector [] 1 [41,19,11,7,5,23,137,547] 42 = true := by decide +kernel

private def holes0 : List (List Nat × Nat) := [([47,43,41,37,31,19,11,7,5,23,137,547], 48), ([61,43,41,37,31,19,11,7,5,23,137,547], 62), ([47,41,37,31,19,11,7,5,23,137,547], 48), ([61,41,37,31,19,11,7,5,23,137,547], 62), ([43,37,31,19,11,7,5,23,137,547], 44), ([47,37,31,19,11,7,5,23,137,547], 48), ([61,37,31,19,11,7,5,23,137,547], 62), ([71,37,31,19,11,7,5,23,137,547], 72), ([41,31,19,11,7,5,23,137,547], 42), ([43,31,19,11,7,5,23,137,547], 44), ([47,31,19,11,7,5,23,137,547], 48), ([37,19,11,7,5,23,137,547], 38), ([41,19,11,7,5,23,137,547], 42)]
private theorem local0 : check selector holes0 6 [19,11,7,5,23,137,547] 20 = true := by decide +kernel
theorem s0 : check selector [] 13 [19,11,7,5,23,137,547] 20 = true := by
  apply graft (extra := 7) (h := local0)
  intro h hh
  simp only [holes0, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact more_fuel 3 s5
  · exact more_fuel 4 s10
  · exact more_fuel 4 s13
  · exact more_fuel 6 s16
  · exact s17
  · exact more_fuel 3 s30
  · exact more_fuel 5 s34
  · exact more_fuel 6 s36
  · exact more_fuel 4 s37
  · exact more_fuel 4 s40
  · exact more_fuel 6 s45
  · exact more_fuel 4 s46
  · exact more_fuel 6 s51

theorem strong_checked : SevenHighStrong.sharpCheck [] 13 [19,11,7,5,23,137,547] 20
    (cert selector [] 13 [19,11,7,5,23,137,547] 20) = true := checked _ _ _ _ _ s0
end SevenHigh.AutomaticCutoff.PartitionedSibling
#print axioms SevenHigh.AutomaticCutoff.PartitionedSibling.s0
#print axioms SevenHigh.AutomaticCutoff.PartitionedSibling.strong_checked
