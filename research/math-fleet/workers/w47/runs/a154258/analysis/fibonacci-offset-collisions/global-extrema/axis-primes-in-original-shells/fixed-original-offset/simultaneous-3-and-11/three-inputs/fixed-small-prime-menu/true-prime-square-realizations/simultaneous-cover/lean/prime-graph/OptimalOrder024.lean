import ElementaryOrder
import OptimalOrder001
import OptimalOrder010
import OptimalOrder019
import OptimalOrder023

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_16836763511864129 : Nat.Prime 16836763511864129 := by
  apply prime_from_factor_list (F:=16836763511864128) (w:=3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,2,2,2,7,7,2477,2167487249] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_7
    · exact prime_2477
    · exact prime_2167487249
  · exact power_one (lowBits 56 16836763511864128) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 16836763511864129, ((3 : ZMod 16836763511864129)^(16836763511864128/2)-1)*v=1 :=
      unit_check 16836763511864129 3 (16836763511864128/2) 8418381755932064 (lowBits 56 (16836763511864128/2)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 16836763511864129, ((3 : ZMod 16836763511864129)^(16836763511864128/7)-1)*v=1 :=
      unit_check 16836763511864129 3 (16836763511864128/7) 4691886996537278 (lowBits 56 (16836763511864128/7)) (by decide +kernel) (by decide +kernel)
    have check_2477 : ∃ v : ZMod 16836763511864129, ((3 : ZMod 16836763511864129)^(16836763511864128/2477)-1)*v=1 :=
      unit_check 16836763511864129 3 (16836763511864128/2477) 11784267823342652 (lowBits 56 (16836763511864128/2477)) (by decide +kernel) (by decide +kernel)
    have check_2167487249 : ∃ v : ZMod 16836763511864129, ((3 : ZMod 16836763511864129)^(16836763511864128/2167487249)-1)*v=1 :=
      unit_check 16836763511864129 3 (16836763511864128/2167487249) 9131545302763073 (lowBits 56 (16836763511864128/2167487249)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_7
    · exact check_7
    · exact check_2477
    · exact check_2167487249

#print axioms prime_16836763511864129
end A154258.OptimalPrimeGraph
