import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder003
import OptimalOrder225
import OptimalOrder020

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_272828071 : Nat.Prime 272828071 := by
  apply prime_from_factor_list (F:=35190) (w:=62336141) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,3,3,5,17,23] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_3
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_23
  · exact power_one (lowBits 18 35190) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 272828071, ((62336141 : ZMod 272828071)^(35190/2)-1)*v=1 :=
      unit_check 272828071 62336141 (35190/2) 136414035 (lowBits 18 (35190/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 272828071, ((62336141 : ZMod 272828071)^(35190/3)-1)*v=1 :=
      unit_check 272828071 62336141 (35190/3) 154081659 (lowBits 18 (35190/3)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 272828071, ((62336141 : ZMod 272828071)^(35190/5)-1)*v=1 :=
      unit_check 272828071 62336141 (35190/5) 88498697 (lowBits 18 (35190/5)) (by decide +kernel) (by decide +kernel)
    have check_17 : ∃ v : ZMod 272828071, ((62336141 : ZMod 272828071)^(35190/17)-1)*v=1 :=
      unit_check 272828071 62336141 (35190/17) 236298695 (lowBits 18 (35190/17)) (by decide +kernel) (by decide +kernel)
    have check_23 : ∃ v : ZMod 272828071, ((62336141 : ZMod 272828071)^(35190/23)-1)*v=1 :=
      unit_check 272828071 62336141 (35190/23) 17496339 (lowBits 18 (35190/23)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_3
    · exact check_3
    · exact check_5
    · exact check_17
    · exact check_23

#print axioms prime_272828071
end A154258.OptimalPrimeGraph
