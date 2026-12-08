import ElementaryOrder
import OptimalOrder001
import OptimalOrder002
import OptimalOrder513
import OptimalOrder514

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_1343005549 : Nat.Prime 1343005549 := by
  apply prime_from_factor_list (F:=1343005548) (w:=2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,2,3,227,493027] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_2
    · exact prime_3
    · exact prime_227
    · exact prime_493027
  · exact power_one (lowBits 33 1343005548) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 1343005549, ((2 : ZMod 1343005549)^(1343005548/2)-1)*v=1 :=
      unit_check 1343005549 2 (1343005548/2) 671502774 (lowBits 33 (1343005548/2)) (by decide +kernel) (by decide +kernel)
    have check_3 : ∃ v : ZMod 1343005549, ((2 : ZMod 1343005549)^(1343005548/3)-1)*v=1 :=
      unit_check 1343005549 2 (1343005548/3) 405155336 (lowBits 33 (1343005548/3)) (by decide +kernel) (by decide +kernel)
    have check_227 : ∃ v : ZMod 1343005549, ((2 : ZMod 1343005549)^(1343005548/227)-1)*v=1 :=
      unit_check 1343005549 2 (1343005548/227) 716468089 (lowBits 33 (1343005548/227)) (by decide +kernel) (by decide +kernel)
    have check_493027 : ∃ v : ZMod 1343005549, ((2 : ZMod 1343005549)^(1343005548/493027)-1)*v=1 :=
      unit_check 1343005549 2 (1343005548/493027) 134204368 (lowBits 33 (1343005548/493027)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_2
    · exact check_3
    · exact check_227
    · exact check_493027

#print axioms prime_1343005549
end A154258.OptimalPrimeGraph
