import ElementaryOrder
import OptimalOrder001
import OptimalOrder010
import OptimalOrder499
import OptimalOrder503

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_758998500988049057 : Nat.Prime 758998500988049057 := by
  apply prime_from_factor_list (F:=758998500988049056) (w:=3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,2,2,2,7,3517,963430811807] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_2
    · exact prime_7
    · exact prime_3517
    · exact prime_963430811807
  · exact power_one (lowBits 62 758998500988049056) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 758998500988049057, ((3 : ZMod 758998500988049057)^(758998500988049056/2)-1)*v=1 :=
      unit_check 758998500988049057 3 (758998500988049056/2) 379499250494024528 (lowBits 62 (758998500988049056/2)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 758998500988049057, ((3 : ZMod 758998500988049057)^(758998500988049056/7)-1)*v=1 :=
      unit_check 758998500988049057 3 (758998500988049056/7) 454053560553620112 (lowBits 62 (758998500988049056/7)) (by decide +kernel) (by decide +kernel)
    have check_3517 : ∃ v : ZMod 758998500988049057, ((3 : ZMod 758998500988049057)^(758998500988049056/3517)-1)*v=1 :=
      unit_check 758998500988049057 3 (758998500988049056/3517) 206208646113788231 (lowBits 62 (758998500988049056/3517)) (by decide +kernel) (by decide +kernel)
    have check_963430811807 : ∃ v : ZMod 758998500988049057, ((3 : ZMod 758998500988049057)^(758998500988049056/963430811807)-1)*v=1 :=
      unit_check 758998500988049057 3 (758998500988049056/963430811807) 469017898779042604 (lowBits 62 (758998500988049056/963430811807)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_2
    · exact check_7
    · exact check_3517
    · exact check_963430811807

#print axioms prime_758998500988049057
end A154258.OptimalPrimeGraph
