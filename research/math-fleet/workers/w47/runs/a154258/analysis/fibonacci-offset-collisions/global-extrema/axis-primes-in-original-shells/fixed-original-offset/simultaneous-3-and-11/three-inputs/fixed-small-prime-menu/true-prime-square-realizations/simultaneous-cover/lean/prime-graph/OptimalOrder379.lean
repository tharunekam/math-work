import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder010
import OptimalOrder378

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_5075204737 : Nat.Prime 5075204737 := by
  apply prime_from_factor_list (F:=5075204736) (w:=5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,2,2,2,2,3,7,1888097] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_1888097
  · exact power_one (lowBits 35 5075204736) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 5075204737, ((5 : ZMod 5075204737)^(5075204736/2)-1)*v=1 :=
      unit_check 5075204737 5 (5075204736/2) 2537602368 (lowBits 35 (5075204736/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 5075204737, ((5 : ZMod 5075204737)^(5075204736/3)-1)*v=1 :=
      unit_check 5075204737 5 (5075204736/3) 522559808 (lowBits 35 (5075204736/3)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 5075204737, ((5 : ZMod 5075204737)^(5075204736/7)-1)*v=1 :=
      unit_check 5075204737 5 (5075204736/7) 3346520349 (lowBits 35 (5075204736/7)) (by decide +kernel) (by decide +kernel)
    have check_1888097 : ∃ v : ZMod 5075204737, ((5 : ZMod 5075204737)^(5075204736/1888097)-1)*v=1 :=
      unit_check 5075204737 5 (5075204736/1888097) 1775332084 (lowBits 35 (5075204736/1888097)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_7
    · exact check_1888097

#print axioms prime_5075204737
end A154258.OptimalPrimeGraph
