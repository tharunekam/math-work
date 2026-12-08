import ElementaryOrder
import OptimalOrder001
import OptimalOrder333
import OptimalOrder334

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_35740415303 : Nat.Prime 35740415303 := by
  apply prime_from_factor_list (F:=35740415302) (w:=5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,4373,4086487] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact prime_2
    · exact prime_4373
    · exact prime_4086487
  · exact power_one (lowBits 38 35740415302) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 35740415303, ((5 : ZMod 35740415303)^(35740415302/2)-1)*v=1 :=
      unit_check 35740415303 5 (35740415302/2) 17870207651 (lowBits 38 (35740415302/2)) (by decide +kernel) (by decide +kernel)
    have check_4373 : ∃ v : ZMod 35740415303, ((5 : ZMod 35740415303)^(35740415302/4373)-1)*v=1 :=
      unit_check 35740415303 5 (35740415302/4373) 21261487633 (lowBits 38 (35740415302/4373)) (by decide +kernel) (by decide +kernel)
    have check_4086487 : ∃ v : ZMod 35740415303, ((5 : ZMod 35740415303)^(35740415302/4086487)-1)*v=1 :=
      unit_check 35740415303 5 (35740415302/4086487) 28807434453 (lowBits 38 (35740415302/4086487)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact check_2
    · exact check_4373
    · exact check_4086487

#print axioms prime_35740415303
end A154258.OptimalPrimeGraph
