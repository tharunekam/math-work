import ElementaryOrder
import OptimalOrder001
import OptimalOrder003
import OptimalOrder010
import OptimalOrder468
import OptimalOrder469
import OptimalOrder471

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_117449900307362771 : Nat.Prime 117449900307362771 := by
  apply prime_from_factor_list (F:=117449900307362770) (w:=7) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,5,7,397,4759,888072457] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_397
    · exact prime_4759
    · exact prime_888072457
  · exact power_one (lowBits 59 117449900307362770) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 117449900307362771, ((7 : ZMod 117449900307362771)^(117449900307362770/2)-1)*v=1 :=
      unit_check 117449900307362771 7 (117449900307362770/2) 58724950153681385 (lowBits 59 (117449900307362770/2)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 117449900307362771, ((7 : ZMod 117449900307362771)^(117449900307362770/5)-1)*v=1 :=
      unit_check 117449900307362771 7 (117449900307362770/5) 80035549998793858 (lowBits 59 (117449900307362770/5)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 117449900307362771, ((7 : ZMod 117449900307362771)^(117449900307362770/7)-1)*v=1 :=
      unit_check 117449900307362771 7 (117449900307362770/7) 82706331990466332 (lowBits 59 (117449900307362770/7)) (by decide +kernel) (by decide +kernel)
    have check_397 : ∃ v : ZMod 117449900307362771, ((7 : ZMod 117449900307362771)^(117449900307362770/397)-1)*v=1 :=
      unit_check 117449900307362771 7 (117449900307362770/397) 28919196469511090 (lowBits 59 (117449900307362770/397)) (by decide +kernel) (by decide +kernel)
    have check_4759 : ∃ v : ZMod 117449900307362771, ((7 : ZMod 117449900307362771)^(117449900307362770/4759)-1)*v=1 :=
      unit_check 117449900307362771 7 (117449900307362770/4759) 41835375983668133 (lowBits 59 (117449900307362770/4759)) (by decide +kernel) (by decide +kernel)
    have check_888072457 : ∃ v : ZMod 117449900307362771, ((7 : ZMod 117449900307362771)^(117449900307362770/888072457)-1)*v=1 :=
      unit_check 117449900307362771 7 (117449900307362770/888072457) 25572317233586592 (lowBits 59 (117449900307362770/888072457)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_5
    · exact check_7
    · exact check_397
    · exact check_4759
    · exact check_888072457

#print axioms prime_117449900307362771
end A154258.OptimalPrimeGraph
