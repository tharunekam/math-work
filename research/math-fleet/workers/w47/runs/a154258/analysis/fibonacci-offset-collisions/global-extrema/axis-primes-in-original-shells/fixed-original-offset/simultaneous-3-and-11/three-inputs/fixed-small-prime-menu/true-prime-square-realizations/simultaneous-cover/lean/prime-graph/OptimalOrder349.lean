import ElementaryOrder
import OptimalOrder001
import OptimalOrder348

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_659981341714576549770017 : Nat.Prime 659981341714576549770017 := by
  apply prime_from_factor_list (F:=659981341714576549770016) (w:=3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,2,2,20624416928580517180313] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_20624416928580517180313
  · exact power_one (lowBits 82 659981341714576549770016) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 659981341714576549770017, ((3 : ZMod 659981341714576549770017)^(659981341714576549770016/2)-1)*v=1 :=
      unit_check 659981341714576549770017 3 (659981341714576549770016/2) 329990670857288274885008 (lowBits 82 (659981341714576549770016/2)) (by decide +kernel) (by decide +kernel)
    have check_20624416928580517180313 : ∃ v : ZMod 659981341714576549770017, ((3 : ZMod 659981341714576549770017)^(659981341714576549770016/20624416928580517180313)-1)*v=1 :=
      unit_check 659981341714576549770017 3 (659981341714576549770016/20624416928580517180313) 106677946334011595440637 (lowBits 82 (659981341714576549770016/20624416928580517180313)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_20624416928580517180313

#print axioms prime_659981341714576549770017
end A154258.OptimalPrimeGraph
