import ElementaryOrder
import SixOrder001
import SixOrder004
import SixOrder017
import SixOrder018

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SixPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_9520665950569 : Nat.Prime 9520665950569 := by
  apply prime_from_factor_list (F:=12444648) (w:=1419255249113) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,3,41,12647] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_41
    · exact prime_12647
  · exact power_one (lowBits 26 12444648) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 9520665950569, ((1419255249113 : ZMod 9520665950569)^(12444648/2)-1)*v=1 :=
      unit_check 9520665950569 1419255249113 (12444648/2) 4760332975284 (lowBits 26 (12444648/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 9520665950569, ((1419255249113 : ZMod 9520665950569)^(12444648/3)-1)*v=1 :=
      unit_check 9520665950569 1419255249113 (12444648/3) 2996299413331 (lowBits 26 (12444648/3)) (by decide +kernel) (by decide +kernel)
    have check_41 : ∃ v : ZMod 9520665950569, ((1419255249113 : ZMod 9520665950569)^(12444648/41)-1)*v=1 :=
      unit_check 9520665950569 1419255249113 (12444648/41) 9094815585458 (lowBits 26 (12444648/41)) (by decide +kernel) (by decide +kernel)
    have check_12647 : ∃ v : ZMod 9520665950569, ((1419255249113 : ZMod 9520665950569)^(12444648/12647)-1)*v=1 :=
      unit_check 9520665950569 1419255249113 (12444648/12647) 7417446905950 (lowBits 26 (12444648/12647)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_41
    · exact check_12647

#print axioms prime_9520665950569
end A154258.SixPrimeGraph
