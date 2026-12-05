import FleetHelpers.FourCoverOps

namespace FleetHelpers.FourCoverPilot
open FourCoverProgram

-- The three disjoint stars realizing the sharp coefficient are graph masks 11, 20 and 32.
-- Index bits in a support correspond to graph masks minus one.
theorem p0 : Pos 0 := zero

theorem p1 : Pos 1024 := by
  apply positive 1024 10 3 [] (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl
    decide +kernel
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl
    · exact face 1024 0 10 (by decide +kernel) p0

theorem p2 : Pos 524288 := by
  apply positive 524288 19 2 [] (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl
    decide +kernel
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl
    · exact face 524288 0 19 (by decide +kernel) p0

theorem p3 : Pos 525312 := by
  apply positive 525312 10 3 [(19,2)] (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> decide +kernel
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact face 525312 524288 10 (by decide +kernel) p2
    · exact face 525312 1024 19 (by decide +kernel) p1

theorem p4 : Pos 2147483648 := by
  apply positive 2147483648 31 1 [] (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl
    decide +kernel
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl
    · exact face 2147483648 0 31 (by decide +kernel) p0

theorem p5 : Pos 2147484672 := by
  apply positive 2147484672 10 3 [(31,1)] (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> decide +kernel
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact face 2147484672 2147483648 10 (by decide +kernel) p4
    · exact face 2147484672 1024 31 (by decide +kernel) p1

theorem p6 : Pos 2148007936 := by
  apply positive 2148007936 19 2 [(31,1)] (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl <;> decide +kernel
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact face 2148007936 2147483648 19 (by decide +kernel) p4
    · exact face 2148007936 524288 31 (by decide +kernel) p2

theorem p7 : Pos 2148008960 := by
  apply positive 2148008960 10 3 [(19,2),(31,1)] (by decide)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> decide +kernel
  · decide +kernel
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl
    · exact face 2148008960 2148007936 10 (by decide +kernel) p6
    · exact face 2148008960 2147484672 19 (by decide +kernel) p5
    · exact face 2148008960 525312 31 (by decide +kernel) p3

end FleetHelpers.FourCoverPilot
