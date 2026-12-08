import ElementaryOrder
import OptimalOrder001
import OptimalOrder003
import OptimalOrder010
import OptimalOrder011
import OptimalOrder367
import OptimalOrder369

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalPrimeGraph
open A154258.Elliptic A154258.KernelPratt A154258.Pocklington


theorem prime_3769136170878191 : Nat.Prime 3769136170878191 := by
  apply prime_from_factor_list (F:=3769136170878190) (w:=7) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [2,5,7,37,127,11458778983] (by decide +kernel)
  · intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_37
    · exact prime_127
    · exact prime_11458778983
  · exact power_one (lowBits 54 3769136170878190) (by decide +kernel) (by decide +kernel)
  · intro p mem
    have check_2 : ∃ v : ZMod 3769136170878191, ((7 : ZMod 3769136170878191)^(3769136170878190/2)-1)*v=1 :=
      unit_check 3769136170878191 7 (3769136170878190/2) 1884568085439095 (lowBits 54 (3769136170878190/2)) (by decide +kernel) (by decide +kernel)
    have check_5 : ∃ v : ZMod 3769136170878191, ((7 : ZMod 3769136170878191)^(3769136170878190/5)-1)*v=1 :=
      unit_check 3769136170878191 7 (3769136170878190/5) 530681162601234 (lowBits 54 (3769136170878190/5)) (by decide +kernel) (by decide +kernel)
    have check_7 : ∃ v : ZMod 3769136170878191, ((7 : ZMod 3769136170878191)^(3769136170878190/7)-1)*v=1 :=
      unit_check 3769136170878191 7 (3769136170878190/7) 514993285934847 (lowBits 54 (3769136170878190/7)) (by decide +kernel) (by decide +kernel)
    have check_37 : ∃ v : ZMod 3769136170878191, ((7 : ZMod 3769136170878191)^(3769136170878190/37)-1)*v=1 :=
      unit_check 3769136170878191 7 (3769136170878190/37) 265439478110701 (lowBits 54 (3769136170878190/37)) (by decide +kernel) (by decide +kernel)
    have check_127 : ∃ v : ZMod 3769136170878191, ((7 : ZMod 3769136170878191)^(3769136170878190/127)-1)*v=1 :=
      unit_check 3769136170878191 7 (3769136170878190/127) 2309987048133408 (lowBits 54 (3769136170878190/127)) (by decide +kernel) (by decide +kernel)
    have check_11458778983 : ∃ v : ZMod 3769136170878191, ((7 : ZMod 3769136170878191)^(3769136170878190/11458778983)-1)*v=1 :=
      unit_check 3769136170878191 7 (3769136170878190/11458778983) 1433093295975130 (lowBits 54 (3769136170878190/11458778983)) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact check_2
    · exact check_5
    · exact check_7
    · exact check_37
    · exact check_127
    · exact check_11458778983

#print axioms prime_3769136170878191
end A154258.OptimalPrimeGraph
